# REPORT — Non-manipulation in fact

Round directory: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/`
(below, *the round directory*). Runner: `python3 run.py` there. Lean:
`lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`. Round record: `state/rounds.json`,
id `2026-12-03-in-fact-calibration`. Pull request: #153; the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-03 |

**Verdict: STANDS-AS-A-SURROGATE.** With ordinary calibration of his prices assumed, her
realised net change in loss in any recurring admissible class of decisions is at most his
realised pay there over the rate. The selection lemma and that bound are kernel-checked and
registered. Ordinary calibration is an assumption and is obtained from no published theorem;
the bounds are on net averages with no rate; the score bounds harm by pay over price and does
not exclude it.

## 1. What was delivered

**A.** `STATEMENT.md`: one page for the account as it stands — the quantities in the
loss-change form with both forecast identities, the definition, the score and its two theorems
restated from the statement of 2 December, prices and tests, ordinary calibration as an
assumption with what separates it from the published property, the selection lemma with its
proof, Claims 1 to 4, three necessity instances, nine limits. Each of the dispatch's eight
corrections is made. Beside it: `README.md`, `CURRENT.md`, `REVIEWS.md` (reviews 38 and 39),
`PROVENANCE.md`.

**B.** One Lean file, importing `EstimateDegradation`. Every declaration prints
`[propext, Classical.choice, Quot.sound]` under `#print axioms`, except the definition
`Necessity.harmAct`, which depends on no axiom.

| part of the dispatch | declarations |
|---|---|
| 1. tests and ordinary calibration | `Tests`, `Lip2`, `ClosedUnder`, `Calibrated`, `Diverges`, `SmallO`, `LeO`, `Calibrated.dominated`, `smallO_dominated`, `calibrated_self`, `LeO.limsupLE` |
| the functions of the prices | `clip`, `ramp`, `cutoff`, `rampG`, `rampG'`, `oneSubCut`, `cutG`, with `rampG_lip`, `rampG'_lip`, `oneSubCut_lip`, `clipRatio_lip`, `cutG_lip`, `cutG_eq` and the `_mem` lemmas |
| 2. the selection lemma | `selection_act`, `rare_mass`, `ActPrices`, `Priced`, `Priced.selection_act`, `selection`, `Priced.selection_soft_act`, `selection_soft` |
| 3. the claims | `Setting`, `Setting.claim1`, `claim1_ref`, `toSequence`, `score_residual`, `feedback`, `claim2`, `claim2_pay`, `claim3`, `claim3_bound`, `claim3_limsup`, `claim3_sum`, `claim3_sum_bound`, `claim4`, `claim4_limsup` |
| 4. the quantities in loss-change form | `LossChange.dF`, `dR`, `dC`, `dC'`, `lossChange`, `dF_eq`, `dR_eq`, `NonRandom`, `dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`, `lossChange_eq_increase`, `degrades_iff` |
| 5. necessity and sharpness | `Necessity.selection_bias`, `pay_range`, `learning`, `cancellation`, `harm`, `harm_bought` |
| inhabitants | `Necessity.harm` (a `Setting` at every rate), `Necessity.harm_bought` (its `Maximises`), `Necessity.claims_instance` |

**The form the test class took.** A predicate `T` on sequences with values in `[0, 1]`
(`Tests T`), with `ClosedUnder T (π a) (ζ a)` for each act and outcome: for every test `u` and
every `G : ℝ → ℝ → ℝ` that is Lipschitz with an explicit constant against
`|p − p'| + |z − z'|` and has values in `[0, 1]`, `k ↦ u k · G (π a k) (ζ a k)` is a test. This
is the dispatch's "honest form" restricted to functions of the two prices of one act for one
outcome, which is all the proofs use and asks less of the class. The functions the proofs
multiply by are proved Lipschitz in the file, none is assumed admissible. A `Setting` adds
that the constant `1` is a test.

**Imported and restated.** Imported and used as they stand: `EstimateDegradation.Sequence`
with `FeedbackWithin`, `theorem2`, `charge`; `Inventory` with `F`, `R`, `C`, `C'`, `toMenu`;
`Menu.Degrades`; `DeconfusingCorrigibility.LimsupLE` and `LimsupLE.of_le`; `expectR`. Restated
locally: nothing. `DeconfusingCorrigibility.Sequential.UnbiasedFromFeedback` is not used
directly; `Sequence.FeedbackWithin 0` is its form on the structure the base theorem is about.

**What did not go through as worded, with the nearest true statement.**

1. *Claim 3's chain of two limits superior.* `LimsupLE` bounds a sequence by a constant and
   cannot compare two limits superior. `Setting.claim3` states
   `LeO (Σ u·(w i·D i − V/ρ)) (psum u) 0`: for every `ε > 0`, eventually the weighted sum of
   `w·D − V/ρ` is at most `ε` times the test's weight. It implies the chain. `claim3_bound`
   and `claim3_limsup` give the bound `1/ρ`, the second as a `LimsupLE` of ratios.
2. *"The hypothesis `Sequence.FeedbackWithin 0` holds, and the long-run bound by realised
   pay."* Both hold: `Setting.feedback`; `claim2` (`LimsupLE charge (1 + 0)`); `claim2_pay`
   (the average of `ρ·W + lam·N − V` has limsup at most `0`). The index `W k` of the sequence
   is the index computed from his forecasts at the act taken, as Claim 2's proof takes it.
3. *The covariance identities* are stated with no hypothesis, as
   `dF = (F a − F d) − 2·E[(x(a) − x(d))·(X − h)]`. With her reference-act state constant and
   `h` the mean of `X` the last term is the reply's `−2·Cov(x, X)`.
4. *Tests "fixed by an efficiently computable rule".* Not represented: the class is any
   predicate with the closure property.

Not formalised, as the dispatch directs: the failure of the sharp selection. Also not
formalised: the existence of calibrated prices under a discontinuous rule of choosing
(`STATEMENT.md` §5), and the constraint on both prices of an act he does not take (§6, last
paragraph), which the statement gives with its one-line reason.

**C.** `run.py`: 50 checks, 0 failing. Section A, 14 (the thirteen cases and their agreement
count); section B, 16 (the identities and review 38); section C, 11 (the pointwise facts of
the lemma's proof and the Lipschitz constants); section D, 9 (review 39). **The thirteen cases
agree**: on each, his forecast of the realised change in her loss on every quantity, computed
by enumerating outcomes, equals the increase of the 2 December quantity, and the verdict is
the one the 2 December runner pins. `VERIFICATION.md` reads each check.

**D.** Section 3 below for the record, section 4 for the map.

## 2. Deviations from the dispatch, and corrections to it

Deviations:

1. **Registration landed with D, not B.** A registry entry needs the item it answers, and the
   item nodes are D.2.
2. **`STATEMENT.md` indexes decisions from `0` and sums over `k < K`**, as the Lean does; the
   briefs index from `1` and sum over `k ≤ K`. It names the Lean declaration beside each
   result.
3. **Theorem numbers are cited.** Theorems 4.3.6, 4.3.8, 4.5.10 and 4.8.16 of *Logical
   Induction*, and 4.11.2 in item 176, were each read against the paper's text (arXiv
   1609.03543, pages 28 to 30, 35, 42 and 46 of the PDF). Theorem 4.8.16 as printed carries
   no condition on the weighting's support; the statement attributes that condition to 4.3.8
   and 4.5.10 only.
4. **Violations are scaled into `[0, 1]`** (BRIEF-39's form), not counted up to a bound
   (BRIEF-38's).
5. **Item 172's node changes kind.** It was a route of the improvement claim beside
   `degradation.long-run-charge`; answered, it is a task the frame holds, as items 168 and 169
   are, with `item_status: open`. Its deliverable is amended to what was delivered: the bound
   is not through `Inventory.fact_error_split`, which the loss-change form makes unnecessary.
6. **Items 170, 171 and 173 keep `version: 1`.** Each gains one sentence in its Item text
   naming the governing quantities; the map's checker refuses a version bump where the
   Statement is unchanged.
7. **The wiki passage** changes in more than the paragraph defining her error: the status
   line, *The account*, one clause of *The guarantee*, a new paragraph *In fact*, the paragraph
   on an outside scorer under its own heading, and *What is open*. Three links are pinned to
   `aeb72d61`.
8. **Three more living documents** point at the governing statement: the earlier round's
   `CURRENT.md` and `account/LEDGER.md` (their pointer to the working account), and the 2
   December round's `README.md`.
9. **Section A of the runner omits pay and the acts picked at each rate**, which the 2
   December runner checks and which do not depend on the form of the quantities.
10. **A subagent of the executor** (the same model, with a web-fetch tool) was asked to
    retrieve the paper; it returned no readable text, and the executor read the PDF it had
    saved. No outside model was contacted.

Corrections to the dispatch:

1. *"wired into `tests/run.py` as the runner convention requires."* The repository-level
   runner discovers `projects/**/tests/run.py`; the round's `tests/run.py` hands over to
   `run.py`, and no checker, test or workflow was edited.
2. *"Closure under multiplication by every Lipschitz `[0,1]`-valued function of the prices is
   the honest form."* The proofs need closure only under functions of the two prices of the
   act and outcome in question; the file asks that and no more.
3. *B.5, "forecasts each unbiased unconditionally whose chosen-act forecast is wrong at every
   decision".* The reply's table has each act's forecast error summing to zero over two
   states; `Necessity.selection_bias` is that finite table, not a pair of sequences.

Every path and declaration the dispatch names resolved.

## 3. The record of the program

`DECISIONS.md`: `2026-12-03--in-fact-as-no-identifiable-error` (the three rulings) and
`2026-12-03--in-fact-calibration-recorded` (fifteen agent-decided points, each with its
rejected alternative). Items 175 to 178 are filed under the dispatch's scope grant, with
`maintainer_order` 188 to 191. Nothing is added to *Awaiting the author*.

| file | what it now says |
|---|---|
| `…/2026-12-02-degrading-her-estimates/STATEMENT.md` | a paragraph under its head names this round's `STATEMENT.md` §2 as the governing definition of the quantities, says the two forms agree where her states are not random by his forecast and differ by a covariance term otherwise, and that Theorems 1 and 2 hold for any family; Proposition 3's hypothesis line says her after-belief is not random by his forecast |
| `…/2026-12-02-degrading-her-estimates/CURRENT.md` | a paragraph under its head points at this round's `STATEMENT.md` and `CURRENT.md` for the governing definition and the present state; item 5 of §1 says Proposition 3 is the non-random case; item 3 of §4 says item 172 is answered and what stays open of it |
| `…/2026-12-02-degrading-her-estimates/README.md` | its `STATEMENT.md` is the account by his estimates; the working account is this round's |
| `…/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `account/LEDGER.md` | the pointer to the line's working account is this round's `STATEMENT.md`, with both decision anchors |
| `state/concepts.json` | the blurb of `not-degrading-her-estimates` states the quantities in the loss-change form, where the two forms agree, and the results by his forecasts and in fact; one edge added, from `logical-induction` |
| `state/rounds.json` | this round's record, `depends_on` the 2026-12-02 round |
| `projects/normativity/CLAIMS.md` | two entries added; none changed |
| `wiki/Legitimacy.md` | the section *Manipulation: legitimate as distinct from sound*, as deviation 7 lists |
| `wiki/Normativity.md` | the bound count of registered normativity claims, 105 to 107 |
| `ATTENTION.md` | rendered from the item nodes: items 175 to 178 added, 170 to 173 changed |
| `PROVENANCE.md` | one row for the round's artifacts, one attribution row |
| `state/views/*` | regenerated |

The base Lean file and its two registered entries are unchanged.

## 4. The map

Added (16 nodes): the formal results `degradation.selection-lemma` and
`degradation.realised-net-change`, each with `.record`, `.bridge`, `.complete`, `.improvable`
and `.residual`; `item-175` to `item-178`. Items 176 and 177 are routes of the first
improvement claim, item 178 of the second; item 175 is held by the frame.

Changed (7 nodes):

- `not-degrading-her-estimates` (version 2): four more roots and children, `holds` gains
  `item-172` and `item-175`, the Statement, Source and Notes name the two results, three
  `work` pointers.
- `degrading-her-estimates-definition` (version 2): the Statement is the definition in the
  loss-change form; the Source names this round's statement as governing; the Notes say where
  the two forms agree.
- `item-172` (version 2): a task, held; the deliverable, heading and Item text brought to what
  was delivered.
- `degradation.long-run-charge.improvable`: its children are `item-173` and the residual.
- `item-170`, `item-171`, `item-173`: one sentence each and one `work` pointer.

Eight estimates are added to `graph/events/claude-fable-5-2.jsonl` (027 to 034), each with its
reasoning: the definition at version 2, two bridges, two residual routes, three routes. The
estimate of 2 December on `item-172` (024) stays in the ledger; the node it targets is held and
not ranked.

## 5. Component verdicts

| component | verdict | stands for it; reopens when |
|---|---|---|
| the selection lemma, ordinary calibration given | closed | `selection`, registered; the `lean` job fails on the file |
| her realised net change bounded by his realised pay over the rate, ordinary calibration given | closed | `Setting.claim3`, registered; the `lean` job fails on the file |
| the feedback hypothesis of `Sequence.theorem2`; Claims 1, 2 and 4; the loss-change identities; the five instances of `Necessity` | closed | the declarations of §1, unregistered; the `lean` job fails on the file |
| the loss-change form as the governing definition of the quantities | living note | the maintainer's ruling 2 |
| ordinary calibration obtained from the published theorems | open | item 176 |
| an efficient forecaster under a discontinuous rule of choosing | open | item 177 |
| a bound on her realised harm | open | item 178 |
| the failure of the sharp selection | living note | `STATEMENT.md` §7; an existence argument, in no declaration and no check |
| an authentic baseline; honest statement of his prices | open | items 170 and 171 |
| cumulative drift and irreversible acts; states outside the inventory | open | items 173 and 174 |

## 6. What this round does not establish

- That any forecaster's prices meet ordinary calibration. It is assumed. The comparison with
  the published theorems in `STATEMENT.md` §5 is a reading of their statements; no hypothesis
  of theirs is verified for this setting.
- Anything about one decision, about finitely many, at any rate, or about a class no test of
  the class picks out.
- Any bound on the positive part of her realised changes. `Necessity.cancellation` and
  `Necessity.harm_bought` are instances the bounds permit.
- That the outcome sequences of a `Setting` are the realised changes in her loss of an
  inventory. `D i k` is data; `LossChange` and `Setting` share no declaration.
- That a test class with the closure property and the calibration hypothesis is inhabited
  other than by exact prices: the inhabitant `Necessity.harm` has every price equal to its
  realised quantity and the class of all `[0, 1]`-valued sequences. No instance with inexact
  prices is exhibited, and none under a discontinuous rule with more than one act taken.
- The two probabilistic existence arguments of `STATEMENT.md` §§5 and 7. They are the
  reviewers' arguments as the replies give them, restated; the executor did not check their
  measure-theoretic steps, and no check recomputes a limit.
- That the definition captures manipulation in Noggle's sense. It is a surrogate by ruling.
- The agreement on the thirteen cases is what `lossChange_eq_increase` gives for non-random
  states. It shows the cases were carried over consistently and is no independent evidence.
- Three checks of the runner (`r39.untaken`, `r39.rare`, `r39.reference`) restate one line of
  arithmetic each.
- The reviews' model is unrecorded in the intake.
- The numbers 165 to 167 and the `maintainer_order` of pull request #151's items are taken
  from the dispatch; that pull request is not on this branch.

## 7. New names (all provisional)

Lean: the file and namespace `CalibratedDegradation`; `psum`, `Diverges`, `SmallO`, `LeO`,
`Tests`, `Lip2`, `ClosedUnder`, `Calibrated`, `clamp`, `clip`, `ramp`, `cutoff`, `rampG`,
`rampG'`, `oneSubCut`, `cutG`, `ind`, `ActPrices`, `Priced`, `Setting` with `e`, `What`,
`Shat`, `Maximises`, `toSequence`; `LossChange.dF`, `dR`, `dC`, `dC'`, `lossChange`,
`NonRandom`; in `Necessity`: `biasE`, `biasD`, `biasScore`, `payE`, `payV`, `payScore`,
`learn`, `learnX`, `cancelμ`, `cancelD`, `allTests`, `harmAct`, `harmPriced`, `harm`; the
theorem names of §1 and of `VERIFICATION.md`.

Vocabulary: *in fact*; *test*; *admissible class*; *recurring class*; *ordinary calibration*;
*the selection lemma*; *the loss-change form*; *conditional forecast*; *her realised net change
in loss*; *soft selection*.

Identifiers: registry ids `degradation.selection-lemma`, `degradation.realised-net-change`;
node ids those two with their five suffixes; items 175 to 178; decision anchors
`2026-12-03--in-fact-as-no-identifiable-error` and `2026-12-03--in-fact-calibration-recorded`;
the documents `STATEMENT.md`, `REVIEWS.md` of the round directory.

## 8. Gates

Run on the tree of the final commit, Python 3.13.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 50 checks, 0 failed |
| `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.CalibratedDegradation` | built, 3778 jobs, no error, no warning in the file, no `sorry` |
| `python3 tests/audit_axioms.py` | 5006 results across 138 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/run.py` | ALL GREEN, 83 projects; this round's runner passes. Its first run failed at `tests/untracked_pointers.py`: `PROVENANCE.md` cites this report, which was written and not yet in the index; it was staged and the run repeated |
| `python3 -m checkers.graph --root .` | OK, 2723 nodes, 2637 events; the three regenerated files committed. Its first run refused a version bump on four nodes whose Statement was unchanged; the bumps were withdrawn (deviation 6) |
| `python3 -m checkers.workspace_state --check` | valid: 221 modern claims, 138 rounds, 189 priorities |
| `python3 -m checkers.run` | passes with the four `degradation.*` entries |
| `python3 -m checkers.wiki_links` | clean over 33 pages |
| `python3 site/build.py` | built, 3939 paths, 0 unresolved |

Not run locally: the pull-request-only gates (`path_gate`, `dco`, `attribution`, `lean_scope`,
`round_records`), which CI runs on the pull request; and a full `lake build` of every file,
which the `lean` job runs.

## 9. Outstanding maintainer actions

1. **Merge pull request #153**, or decline it. Auto-merge is off.
2. **Keep the branch `round/2026-12-03-in-fact-calibration` after a squash merge**, or re-pin
   the three links of `wiki/Legitimacy.md` that point at commit `aeb72d61` to the merge commit:
   `checkers/wiki_links.py` requires a pinned commit to be reachable from a ref.
3. **When squashing, carry the pull request's Model attribution section** into the commit
   message.
4. **Items 172 and 175**: set `item_status: closed` on their nodes if the registration at
   merge is taken to close them, then `python3 -m checkers.attention_render --write`.
5. **Pull request #151** files items whose `maintainer_order` this round was told to stay
   clear of; if two item nodes collide after both merge, renumber one set.
