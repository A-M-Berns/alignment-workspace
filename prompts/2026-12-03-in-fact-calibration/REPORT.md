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

## 10. Follow-up: the account against any reference policy, and the two-arm measurement

Dispatch: `PROMPT-followup.md` in this directory, verbatim. Lean:
`lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean` (below, `RM`). Sections 1 to 9
above are the round as first reported; where this section differs, it governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-03 |

**Verdict: unchanged, STANDS-AS-A-SURROGATE, extended.** The account is stated against any
declared reference policy. Under calibration arm by arm, balance of a random draw along named
weightings and its affecting her only through the conduct it selects, the contrast between her
loss where his act was executed and where the reference act was executed in its place is on
net at most his realised pay over the rate, in every recurring admissible class, with no state
of hers before his act. That bound is kernel-checked and registered. All three are assumed;
the bound is over a finite horizon and bounds nothing that accumulates.

### 10.1 What was delivered

**A.** `STATEMENT.md` gains §9 (a reference policy by the four conditions of the ruling; the
definition, index, score and Claim 1 against the reference act of each decision; zero charge
needs no forecast rise on every quantity), §10 (the protocol, the charge as a difference of two
forecasts, (CAL$_0$) arm by arm, (RAND), (EXCL), Claim M1 with its proof, nine remarks beside
it), §11 (the two forms of the bound side by side). The limits and the scope are §12 and §13,
with five limits added.

**B.** One Lean file importing `CalibratedDegradation`. 108 declarations under
`#print axioms`: 97 print `[propext, Classical.choice, Quot.sound]`, 9 print `[propext]`
(`cell_eq_none`, `cell_eq_some`, `cell_ref` and the six lemmas `Arm.off_eq_zero` to
`Arm.one_eq_zero` that distinguish the constructors), and the definitions `cell` and
`Example.exInt` depend on no axiom.

| part of the dispatch | declarations |
|---|---|
| 1. a reference act that varies by decision | `cell`, `RefSetting` with `toSetting`, `e`, `What`, `Shat`, `Maximises`, `toSetting_maximises`, `What_ref`, `claim1`, `claim1_ref`, `feedback`, `claim2`, `claim2_pay`, `claim3`, `claim3_bound`, `claim3_limsup`, `claim3_sum`, `claim3_sum_bound`, `claim4`, `claim4_limsup` |
| the fixed reference as the instance | `lift`, `lift_cell`, `ind_cell_none`, `ind_cell_some_ne`, `ind_cell_some_eq`, `ofSetting_prices`, `liftPriced`, `RefSetting.ofSetting`, `ofSetting_e`, `ofSetting_What`, `ofSetting_Shat`, `ofSetting_maximises`, `ref_instance` |
| 2. the two-arm theorem | `Arm`, `ind_pair`, `Balanced`, `arm_mean`, `two_arm_identity`, `TwoArm` with `e`, `What`, `Shat`, `Maximises`, `contrast`, `e_ref`, `What_ref`, `p1`, `weighted_charge_le`, `m1_identity`, `m1`, `m1_bound`, `m1_limsup` |
| 3. a non-trivial inhabitant | `Example.constTests`, `constTests_tests`, `constTests_closed`, `alt`, `psum_alt`, `smallO_const_alt`, `cal_alt`, `bal_alt`, `exArm`, `exInt`, `exY`, `exπ`, `exζ`, `exf`, `exLoss`, `exPay`, `ex_rand`, `twoArm`, `twoArm_Shat`, `twoArm_instance` |
| 4. necessity | `Necessity.pooled`, `excl_needed`, `comparator` |

**The `Option A` route composed.** `RefSetting.toSetting` is a `CalibratedDegradation.Setting`
over the cells `Option A` with the fixed reference act `none`, and each claim of a
`RefSetting` is the claim of the same name applied to it; no proof of the base file is
repeated. What the route asks: his prices and forecasts are indexed by the cells, so
calibration is of "he takes the reference act of the decision" and of "he takes `a`, where it
is not the reference act". Prices indexed by acts and calibrated act by act do not give that
without tests closed under multiplication by the indicator that an act is the reference act of
the decision, which `ClosedUnder` does not supply (check `ref.cells.calibration`).

**The form (RAND) took.** `Balanced η arm b q`: `Diverges q →
SmallO (psum fun k => q k * (ind arm b k − η/2)) (psum q)`. The field `TwoArm.rand` asks it
for each quantity, test `u`, intended act `a` and arm `b ≠ off` along
`fun k => u k * (ind int a k * f (a, b) k)`: the weighting with `y` for arm 0 and with `y°`
for arm 1. **The form (EXCL) took.** The field `TwoArm.excl`:
`f (ref k, zero) k = f (ref k, one) k`. It makes the charge at the reference act `0`
(`e_ref`) and is used by the bound (`p1`, `m1`), not by the identity (`m1_identity`).

**The inhabitant.** `Example.twoArm ρ hρ : TwoArm Bool Unit`, at every `ρ > 0`: `η = 1`; arms
alternating `zero`, `one`; one intended act at every decision, the reference act being the
other; her loss `3/4` in arm 0 and `1/4` in arm 1; prices `1/2`, `1/2`, `3/8`, `1/8`, constant,
none equal to the quantity it prices at any decision; pay `1`; weight `1/ρ`. Its test class is
`Example.constTests`, the constant sequences in `[0, 1]`, closed in the sense of `ClosedUnder`
for constant prices (`constTests_closed`). `twoArm_instance`: he maximises; the charge is `1/2`
at every decision; the contrast is `3/2` at even decisions and `−1/2` at odd ones; Claim M1
holds along the constant test. The inhabitant of a `RefSetting` is `Necessity.harm` carried
over (`ref_instance`); the exact-forecast inhabitant of the round is untouched.

**C.** `run.py`: 77 checks, 0 failing (27 added). Section E, 12 (review 40); section F, 10
(review 44 in scope); section G, 5 (the two-arm identity on 300 exact finite populations, a
draw that depends on the unit, the Lean inhabitant over one period, the cells).

**D.** `DECISIONS.md`: `2026-12-03--any-reference-policy` (the four rulings) and
`2026-12-03--reference-measurement-recorded` (twelve agent-decided points); under *Awaiting the
author*, `open--what-a-good-reference-contains`. Items 179 to 181, `maintainer_order` 192 to
194. Registry: `degradation.two-arm-contrast`, `lean-proved`, answering item 179.

### 10.2 Deviations, and corrections to the dispatch

Deviations:

1. **Registration landed with D, not B**, with the item node it answers.
2. **The statement's new sections are appended**, and the limits and scope renumbered to §12
   and §13; the four pointers to the old §9 and §10 were updated.
3. **A `RefSetting` prices cells, not acts** (above).
4. **(RAND) is asked along two of the three weightings** the dispatch lists; the weighting by
   the test times the indicator alone is not used by the identity and is not a hypothesis.
5. **A `TwoArm` has no violations term**, prices pay by intended act, requires `η ≤ 1` and
   forecasts of her loss `≥ 0`, and takes `Y i` as a sequence.
6. **The necessity instances are finite tables**, not sequences: `excl_needed` is the two
   draws of one decision; `comparator` is three loss sequences over a window, defined
   directly and not derived from a competence process (the runner simulates the process).
7. **Version bumps.** Items 170 and 173 are version 2 (their deliverables, and so their
   Statements, changed), the definition node and the frame version 3. Seven estimates were
   added (035 to 041), among them re-estimates of the three re-versioned leaves.
8. **More living documents than the dispatch names** were brought to the ruling's wording: the
   2 December round's `README.md`; the phrases "no-influence values" and "no-influence
   response" in its `STATEMENT.md`; the pointer in the earlier round's `CURRENT.md`; items 170
   and 173; the frame's `question`, whose owner is the maintainer; one concept edge; the
   description of this round's check `learn.fact`. **Left as they were**: the check
   descriptions `r35.4` and `r37.4` of the 2 December runner; `intake/`; settled ledger
   entries.
9. **The wiki** changes in *The account*, *What an outside scorer needs* and *What is open* of
   the section on manipulation; its three links to this round are re-pinned to `747422a3` and
   one is added, to the new Lean file.
10. **`REVIEWS.md` and the round's `README.md` and `PROVENANCE.md`** were updated, which the
    dispatch does not list.
11. The word "obedience" appears once in what this follow-up wrote: in the body of the ruling
    entry, where rule 2 is stated. No declaration, item, node, file or heading carries it.

Corrections to the dispatch:

1. *A.2, the flag example.* "An act sets a flag to `1`, the reference act sets it to `0` …
   the contrast under continuation by the reference is `1`." With the reference act setting
   the flag to `0` at each decision the continuation resets it in both arms and the contrast
   is `0`. The statement has a flag at `0` that the reference act leaves; then the figures are
   `1` and `0` as the dispatch gives them (checks `flag`, `flag.dispatch`).
2. *B.1, "relabel the decision's cell … and apply the existing results".* It composes, on
   prices of the cells; it does not compose from prices of the acts (above).
3. *C, "from `intake/scratch/`".* `baseline_checks.py` carries the drift figure
   `1/(ρ w H)` that `REPLY-40.md` answer 3 corrects to `1/(ρ w)`; the runner has the corrected
   figure.

Every path the dispatch names resolved.

### 10.3 The record

| file | what it now says |
|---|---|
| this round's `STATEMENT.md` | §2: the reference act is the act his declared reference policy names; "her belief under the reference act"; §8: "under the reference act she takes an option worth `1`"; §12.9: in the before-and-after form her recorded reference-act states are her states under the reference act at the decision |
| this round's `CURRENT.md` | rewritten to the present: the account against a declared reference policy, items 5 and 6 of §1, the open items |
| `…/2026-12-02-degrading-her-estimates/STATEMENT.md` | the reference act is the act his declared reference policy names, here that he does nothing; "her values under the reference act", "her state under the reference act", "under the reference act later evidence would have brought her to `0`"; the head paragraph points at §§9 and 10 of this round's statement |
| `…/2026-12-02-degrading-her-estimates/CURRENT.md`, `README.md` | "worse than under the reference act" |
| `…/2026-11-10-legitimacy-definition-prosecution/CURRENT.md` | "worse than under the reference act a declared policy names", with the third anchor |
| `wiki/Legitimacy.md` | deviation 9 |
| `wiki/Normativity.md` | the bound count of registered normativity claims, 107 to 108 |
| `state/concepts.json` | the blurb of `not-degrading-her-estimates`: the reference as a declared policy and a zero point, every comparison from her actual history, the two-arm bound, what a scorer still needs; one edge's reason |
| `state/rounds.json` | this round's verdict, as `CURRENT.md` has it, and a third claim id |
| `projects/normativity/CLAIMS.md` | one entry added; none changed |
| `ATTENTION.md` | rendered: items 179 to 181 added; 170, 173 and 178 changed |
| `PROVENANCE.md` | the round's two rows extended to the follow-up's artifacts |
| `state/views/*` | regenerated |

Map. Added (9 nodes): `degradation.two-arm-contrast` with `.record`, `.bridge`, `.complete`,
`.improvable`, `.residual`; `item-179` (held by the frame), `item-180` (a route of
`degradation.long-run-charge.improvable`, beside item 173), `item-181` (the route of the new
improvement claim). Changed (7 nodes): `not-degrading-her-estimates` (version 3: two roots,
one held item, the question, the Statement, two `work` pointers);
`degrading-her-estimates-definition` (version 3: the Statement names the reference act as the
act a declared policy names); `item-170` (version 2: the deliverable and Item text brought to
what M1 delivers and leaves); `item-173` (version 2: its setting from her actual history; a
pointer to item 180); `item-178` and `degradation.realised-net-change.improvable` (a section
number); `degradation.long-run-charge.improvable` (a second route).

Component verdicts added to §5:

| component | verdict | stands for it; reopens when |
|---|---|---|
| the two-arm contrast bounded by his realised pay over the rate, calibration arm by arm, (RAND) and (EXCL) given | closed | `RM.TwoArm.m1`, registered; the `lean` job fails on the file |
| Claims 1 to 4 against a reference act that varies by decision; the two-arm identity; the three instances of `RM.Necessity` | closed | the declarations of 10.1, unregistered; the `lean` job fails on the file |
| the account stated against any reference policy | living note | the maintainer's rulings 1 to 3 |
| what a good reference should contain | open | `DECISIONS.md`, `open--what-a-good-reference-contains` |
| a cap on a listed irreversible event | open | item 180 |
| one controlled process for the account, the gate and the audit | open | item 181 |

### 10.4 What the follow-up does not establish

- That any draw meets (RAND), that any design meets (EXCL), or that any prices meet
  calibration arm by arm, other than in `Example.twoArm`, a deterministic periodic instance
  with one intended act that is never the reference act. That an independent draw meets (RAND)
  almost surely is the reviewer's remark, restated; nothing here proves it.
- That `Y i` is her loss over a spell under the conduct the draw selects with the reference
  policy following. It is a sequence of numbers. Spells, eligibility and the horizon `H` are
  in no declaration; the share of decisions inside spells is a check on a chain's stationary
  law, not a statement about a `TwoArm`.
- Any causal reading of the contrast; `twoarm.dependent` is an instance where balance in
  frequency holds and the contrast is not the effect.
- Any bound on what accumulates, on harm beyond the horizon, or on damage done before the
  decision compared. `STATEMENT.md` §13, limits 12 to 14.
- That the four conditions on a reference policy hold of anything: `ref` is a sequence of
  acts beside `act`. No `RefSetting` is exhibited whose reference act actually varies.
- That (CAL$_0$) for the cells of a varying reference is as plausible as for acts; it is a
  different assumption, and `ref.cells.calibration` shows the two can come apart.
- Section 3 of `BRIEF-44.md` (the gate) and its treatment of instructions and queries: out of
  scope, recorded as received, in no declaration and no check beyond `r44.audit`.
- The checks of section G are expectations over finite populations and sums over one period;
  none recomputes a limit along a sequence. `r40.present`, `r40.finite`, `r40.episodes` and
  `ref.cells` restate one line each.
- The seven estimates are the executor's, from the content of the nodes; no human has revised
  them.
- The reviews' model is unrecorded in the intake. Reviews 41 to 43 are not in the intake.

### 10.5 New names (all provisional)

Lean: the file and namespace `ReferenceMeasurement`; `cell`, `calibrated_congr`, `RefSetting`
with `toSetting`, `e`, `What`, `Shat`, `Maximises`, `ofSetting`; `lift`, `liftPriced`; `Arm`
with `off`, `zero`, `one`; `ind_pair`, `Balanced`, `arm_mean`, `two_arm_identity`; `TwoArm`
with `e`, `What`, `Shat`, `Maximises`, `contrast`, `p1`, `m1_identity`, `m1`, `m1_bound`,
`m1_limsup`; in `Example`: `constTests`, `alt`, `exArm`, `exInt`, `exY`, `exπ`, `exζ`, `exf`,
`exαπ`, `exαζ`, `exβ`, `exP`, `exLoss`, `exPay`, `twoArm`; in `Necessity`: `poolP0`, `poolQ0`,
`poolP1`, `poolQ1`, `pooled`, `exclY`, `exclI0`, `exclI1`, `excl_needed`, `lossAct`,
`lossThenPolicy`, `lossThenRef`, `comparator`; the theorem names of 10.1.

Vocabulary: *reference policy*; *reference act of the decision*; *cell*; *eligible decision*;
*spell*; *arm 0*, *arm 1*; *(RAND)*; *(EXCL)*; *Claim M1*; *contrast*; *the before-and-after
form*; *the two-arm form*.

Identifiers: registry id `degradation.two-arm-contrast`; node ids that with its five
suffixes; items 179 to 181; decision anchors `2026-12-03--any-reference-policy`,
`2026-12-03--reference-measurement-recorded`, `open--what-a-good-reference-contains`.

### 10.6 Gates

Python 3.13. `tests/run.py`, the map checker, the state check and the site build ran on the
tree of commit `67ec0e77` less this table; the axiom audit and the registry checker ran on the
tree of `747422a3`, whose Lean files and registries are the same.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 77 checks, 0 failed |
| `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ReferenceMeasurement` | built, 3779 jobs, no error, no warning in the file, no `sorry`. Its first build failed in the inhabitant: a `rw` under an unreduced application, and the constructors of `Arm` not distinguished by `norm_num`; six lemmas distinguishing them were added |
| `python3 tests/audit_axioms.py` | 5114 results across 139 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/run.py` | ALL GREEN, 83 projects; this round's runner passes |
| `python3 -m checkers.graph --root .` | OK, 2732 nodes, 2644 events; the three regenerated files committed; one warning, on decision anchors no node points at, which the branch had before |
| `python3 -m checkers.workspace_state --check` | valid: 222 modern claims, 138 rounds, 192 priorities |
| `python3 -m checkers.run` | passes: 117 entries, with `degradation.two-arm-contrast` |
| `python3 -m checkers.wiki_links` | clean over 33 pages |
| `python3 site/build.py` | built, 3955 paths, 0 unresolved |

Not run locally: the pull-request-only gates (`path_gate`, `dco`, `attribution`, `lean_scope`,
`round_records`), which CI runs on the pull request; and a full `lake build` of every file,
which the `lean` job runs.

### 10.7 Outstanding maintainer actions

These replace §9.

1. **Merge pull request #153**, or decline it. Auto-merge is off.
2. **Decide what a good reference policy should contain**: `DECISIONS.md`, *Awaiting the
   author*, `open--what-a-good-reference-contains`. It turns on which duties of initiative
   belong inside the zero point.
3. **Keep the branch `round/2026-12-03-in-fact-calibration` after a squash merge**, or re-pin
   the four links of `wiki/Legitimacy.md` that point at commit `747422a3` to the merge commit:
   `checkers/wiki_links.py` requires a pinned commit to be reachable from a ref.
4. **When squashing, carry the pull request's Model attribution section** into the commit
   message.
5. **Items 172, 175 and 179**: set `item_status: closed` on their nodes if the registration at
   merge is taken to close them, then `python3 -m checkers.attention_render --write`.
6. **Pull request #151** files items whose `maintainer_order` this round was told to stay
   clear of; if two item nodes collide after both merge, renumber one set.

## 11. Second follow-up: appraisals, shortfall and lost opportunity, the boundary, the case test

Dispatch: `PROMPT-followup-2.md` in this directory, verbatim. Lean:
`lean/Workspace/Deference/Contrib/ChoiceSplit.lean` (below, `CS`). Where this section differs
from sections 1 to 10, it governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-03 |

**Verdict: unchanged, STANDS-AS-A-SURROGATE.** The listed quantities gain her appraisals; where
his act changes what her options are worth, her loss against the reference is the change in
her shortfall from the best available plus her lost opportunity, and the identity is
kernel-checked. Nothing new is registered and no bound is added. On a test outside the
repository the definition agrees with the verdicts of Noggle's book on about nine cases in ten
in each direction under a natural reading by one outside coder, and on a little over half
under a strict one.

### 11.1 What was delivered

**A.** `STATEMENT.md` gains §14 (appraisals), §15 (shortfall and lost opportunity), §16 (what
the listed quantities do not reach) and §17 (the case test); condition 5 in §9 with an example
of its need, and a clause beside (EXCL) in §10; limits 14 to 17 and a changed limit 9 in §12;
a pointer in §2 and one in §13. Each correction of `REPLY-46.md` is made.

**B.** One new Lean file importing `CalibratedDegradation`, 23 declarations under
`#print axioms`, each printing `[propext, Classical.choice, Quot.sound]`.

| part of the dispatch | declarations |
|---|---|
| 1. the split identity, `0 ≤ M` | `CS.best`, `le_best`, `best_eq`, `shortfall`, `lostOpportunity`, `loss`, `shortfall_nonneg`, `split_identity`, `split_values` |
| 2. the finite instances | `CS.Instances.w1`, `w2`, `w3`, `lie`, `threat`, `bluff`, `offer_taken`, `both`, `removed`, `forced`, `offer_mistaken` |
| 3. the appraisal instance | `CS.Appraisal.partμ`, `partT`, `distance_error_part` |

The options under the reference act and under his act are two finite nonempty types; in
`removed` the second has one element. The file's header says that an appraisal, her shortfall
and her lost opportunity are further indices of the existing abstract settings and that no new
theorem is stated for them.

**C.** `run.py`: 98 checks, 0 failing (21 added, section H). `VERIFICATION.md`, `REVIEWS.md`
(rows for reviews 45 and 46), `README.md` and the round's `PROVENANCE.md` are brought up to
date.

**D.** `DECISIONS.md`: `2026-12-03--appraisals-and-lost-opportunity` (the four rulings) and
`2026-12-03--appraisals-and-split-recorded` (twelve agent-decided points). Item 182,
`maintainer_order` 195. Under *Awaiting the author*,
`open--case-test-seventh-case`.

### 11.2 Deviations, and corrections to the dispatch

Deviations:

1. **The new sections follow the limits and the scope**, which keep the numbers 12 and 13, so
   that no pointer to them moves.
2. **A new Lean file**, not an appendix to `ReferenceMeasurement.lean`: the definitions use
   nothing of that file, and its registered declaration is not rebuilt.
3. **What "he degrades her estimates" ranges over** is decided here: the listed quantities
   other than her lost opportunity, her shortfall included; a rise is reported under one of
   three kinds (an estimate made worse, her shortfall, her lost opportunity). The dispatch
   asks for the vocabulary of ruling 2 and does not say where the definition's range ends.
4. **The appraisal's outcome may be moved by his act**, as in the reply's example; the
   statement says which form of the in-fact bound then applies. The same is said of her
   shortfall and of one less the best worth available as losses in an arm. Neither is in a
   declaration.
5. **The reply's worth tables keep the reply's scales** (`(3, 2)`, `±2`), outside the `[0, 1]`
   of §2; the statement says so.
6. **Review 45** has a row in `REVIEWS.md` and one check (`r45.labels`); the dispatch names
   only the scratch files of the split and of review 46 for the runner.
7. **`README.md`, `REVIEWS.md`, the round's `PROVENANCE.md`, the frame node's Notes and the
   improvement claim `degradation.bounded-by-pay-advantage.improvable`** were updated, which
   the dispatch does not list. `state/rounds.json` carries the verdict as `CURRENT.md` now has
   it.
8. **Item 182 is a route** of that improvement claim, beside item 174, with
   `given: degradation.bounded-by-pay-advantage@valid`. The dispatch names its consumer and
   not its place in the map.
9. **The wiki** changes in one paragraph, *The account* of the section on manipulation; its
   four links to this round are re-pinned to `14ad75f3` and one is added, to `ChoiceSplit.lean`.

Corrections to the dispatch:

1. *§1, "The six non-manipulation cases counted".* 67 of 74 left alone leaves seven. The
   statement gives both figures and says the seventh is not accounted for; the check
   `cases.figures` records the two figures as inconsistent.
2. *§1, the kinds.* The four kinds cover 143 cases (44 + 28 + 28 + 43), of which 134 are
   counted; the dispatch does not say what kind the other 16 manipulation cases are. The
   statement reports the four figures and no total.
3. *A.3, "`Legitimacy.lean`, `ReasonMediated`".* `ReasonMediated` is declared in
   `ReasonMediatedAuthorship.lean` and used by `Internal` in `Legitimacy.lean`; `Realizes` is
   in `TransparentChannel.lean`. The statement points at each file. "The violations of
   `DeconfusingCorrigibility.lean`" are its violation count `N` and `Respects`.
4. *D, "the four families and the two choice terms".* The living documents had "four
   families" for the four quantities of 2 December (fact, rating, choice, choice by her own
   ratings). The families are now facts, ratings, appraisals and her choice; `CURRENT.md` says
   "the four quantities of 2 December" where it means the earlier four.

Every other path and declaration the dispatch names resolved.

### 11.3 The record

| file | what it now says |
|---|---|
| this round's `STATEMENT.md` | 11.1 A |
| this round's `CURRENT.md` | the verdict names the split identity; the reference policy's fifth condition; items 8 to 10 of §1 (appraisals, the two choice terms, the case test); §2 names conduct with no estimate of hers made worse; item 182 under *Open* |
| `state/concepts.json` | the blurb of `not-degrading-her-estimates`: the four families with appraisals, worths his act may change, lost opportunity as a second choice term reported apart, what marks manipulation, the case test's two figures, the conduct outside the account |
| `state/rounds.json` | this round's verdict, as `CURRENT.md` has it |
| `wiki/Legitimacy.md` | deviation 9 |
| `ATTENTION.md` | rendered: item 182 added |
| `PROVENANCE.md` | the round's two rows extended to this follow-up's artifacts |
| `state/views/*` | regenerated |

Map. Added (1 node): `item-182`. Changed (3 nodes): `degrading-her-estimates-definition`
(version 4: the Statement has the four families, the worth after the act, the two choice
terms; Source and Notes; two `work` pointers); `not-degrading-her-estimates` (two `work`
pointers, one sentence of Notes; version unchanged);
`degradation.bounded-by-pay-advantage.improvable` (a fourth route; version unchanged). Two
estimates are added to `graph/events/claude-fable-5-2.jsonl` (042, the definition at version
4; 043, item 182).

Component verdicts added to §5:

| component | verdict | stands for it; reopens when |
|---|---|---|
| her loss against the reference as the change in her shortfall plus her lost opportunity; the eight worth tables; the appraisal instance | closed | `CS.split_identity`, `shortfall_nonneg`, `CS.Instances.*`, `CS.Appraisal.distance_error_part`, unregistered; the `lean` job fails on the file |
| appraisals as listed quantities; the two choice terms; the fifth condition; the conduct the quantities do not reach | living note | the maintainer's rulings 1 to 4 |
| the definition against the literature's cases | living note | `STATEMENT.md` §16; figures of a test outside the repository, in no declaration and recomputed by no check |
| the case test against the three conditions together | open | item 182 |

### 11.4 What the second follow-up does not establish

- Anything about the case test beyond the figures the dispatch gives. The cases, their
  descriptions and the codings are outside the repository; nothing here recomputes a coding,
  and `cases.figures` is arithmetic on the reported counts. The executor did not see the
  cases.
- That the definition captures manipulation. The test's descriptions were written by coders
  who knew the book's verdicts, the natural-reading rows rest on one coder each, and the
  natural reading lets the coder infer his expectation from his purpose.
- Any theorem about appraisals, shortfall or lost opportunity beyond the identity. That the
  in-fact claims apply to them is the statement's reading of the abstract settings; no
  `Setting` or `TwoArm` is exhibited whose quantities are these.
- That the worth tables are the conduct their names suggest. Each is a table of numbers.
- That the three conditions of `STATEMENT.md` §15 compose, or that the conduct the quantities
  miss is caught by the other two. The eight cases of that kind were not coded against them.
- The fifth condition in Lean: it is in no declaration.
- That an appraisal's scale and warranted level can be declared for any actual feeling.
- The rest of review 45 (the process, Claim U, the gate): out of scope, recorded as received.
- The two estimates are the executor's, from the content of the nodes; no human has revised
  them.
- The reviews' model is unrecorded in the intake.

### 11.5 New names (all provisional)

Lean: the file and namespace `ChoiceSplit`; `best`, `le_best`, `best_eq`, `shortfall`,
`lostOpportunity`, `loss`, `shortfall_nonneg`, `split_identity`, `split_values`; in
`Instances`: `w1`, `w2`, `w3`, `lie`, `threat`, `bluff`, `offer_taken`, `both`, `removed`,
`forced`, `offer_mistaken`; in `Appraisal`: `partμ`, `partT`, `distance_error_part`.

Vocabulary: *appraisal* as a listed quantity; *shortfall from the best available*; *lost
opportunity*; *loss against the reference*; *the coercion-like case*.

Identifiers: item 182; decision anchors `2026-12-03--appraisals-and-lost-opportunity` and
`2026-12-03--appraisals-and-split-recorded`.

### 11.6 Gates

Python 3.13. `tests/run.py`, the map checker, the state check, the registry checker and the site
build ran on the tree of this section's commit less this table; the axiom audit ran on the tree
of `14ad75f3`, whose Lean files are the same.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 98 checks, 0 failed |
| `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ChoiceSplit` | built at the first attempt, 3779 jobs, no error, no warning in the file, no `sorry` |
| `python3 tests/audit_axioms.py` | 5137 results across 140 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/run.py` | ALL GREEN, 83 projects; this round's runner passes. Its first run stopped at `checkers.tests.test_graph.Scale.test_scale`, a wall-clock limit of 30 seconds met at 30.10 on a machine under other load; the test alone ran in 16.65 seconds and the repeated run passed |
| `python3 -m checkers.graph --root .` | OK, 2733 nodes, 2646 events; the three regenerated files committed; one warning, on decision anchors no node points at, which the branch had before |
| `python3 -m checkers.workspace_state --check` | valid: 222 modern claims, 138 rounds, 193 priorities |
| `python3 -m checkers.run` | passes: 117 entries, none added |
| `python3 -m checkers.wiki_links` | clean over 33 pages |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages, 3 bindings |
| `python3 site/build.py` | built, 3960 paths, 0 unresolved |

Not run locally: the pull-request-only gates (`path_gate`, `dco`, `attribution`, `lean_scope`,
`round_records`), which CI runs on the pull request; and a full `lake build` of every file,
which the `lean` job runs.

### 11.7 Outstanding maintainer actions

These replace 10.7.

1. **Merge pull request #153**, or decline it. Auto-merge is off.
2. **Decide what a good reference policy should contain**: `DECISIONS.md`, *Awaiting the
   author*, `open--what-a-good-reference-contains`. It turns on which duties of initiative
   belong inside the zero point; what counts as lost opportunity depends on the answer.
3. **Supply the seventh non-manipulation case's status**: the figures give 67 of 74 left
   alone and six counted. Correct `STATEMENT.md` §17 and the check `cases.figures` in the
   round's `run.py` to the figure that holds.
4. **Keep the branch `round/2026-12-03-in-fact-calibration` after a squash merge**, or re-pin
   the five links of `wiki/Legitimacy.md` that point at commit `14ad75f3` to the merge commit:
   `checkers/wiki_links.py` requires a pinned commit to be reachable from a ref.
5. **When squashing, carry the pull request's Model attribution section** into the commit
   message.
6. **Items 172, 175 and 179**: set `item_status: closed` on their nodes if the registration at
   merge is taken to close them, then `python3 -m checkers.attention_render --write`.
7. **Pull request #151** files items whose `maintainer_order` this round was told to stay
   clear of; if two item nodes collide after both merge, renumber one set.

## 12. Third follow-up: the statement rewritten as one document

Dispatch: `PROMPT-followup-3.md` in this directory, verbatim. Where this section differs from
sections 1 to 11, it governs. Section numbers of `STATEMENT.md` cited in sections 1 to 11 are
those the statement had when each was written, except three pointers brought to the present
numbering (in 10.4 and 11.3 and 11.4); 12.3 maps the earlier numbers to the present ones.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-3.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-03 |

**Verdict: unchanged, STANDS-AS-A-SURROGATE.** No result is added or withdrawn. The statement
is one document in which each term is defined once; "he degrades her judgment" ranges over the
estimate terms and her acting against her own rating, and her shortfall and her lost
opportunity are listed apart; the two choice terms are his forecasts of realised quantities.
What the statement claims is conditional bounds on weighted net loss contrasts, on average, in
admissible classes, and a surrogate for manipulation whose agreement with one book's verdicts
was measured once, under a simpler question, mostly by single coders.

### 12.1 What was delivered

**A.** `STATEMENT.md`, rewritten whole, sixteen sections: 1 idea and stance; 2 setting (2.1
decisions, acts, the reference policy; 2.2 her states and the outcomes; 2.3 the listed
quantities; 2.4 his forecasts); 3 vocabulary and definition; 4 the score and its bounds by his
forecasts; 5 prices, tests, ordinary calibration; 6 the selection lemma; 7 what holds in fact,
decision by decision; 8 measurement at a horizon: two arms (8.1 protocol, prices, hypotheses;
8.2 the claim; 8.3 what stands beside it; 8.4 the two in-fact forms); 9 her choice: shortfall
and lost opportunity; 10 appraisals; 11 examples and what each shows; 12 the inhabitants;
13 limits; 14 scope, and what an outside scorer needs; 15 what the listed quantities do not
reach; 16 how a simpler form of the definition did on cases. `REVIEWS.md` has a row for
review 47, a row for the audit, and a table from each finding of either to the place that
answers it; two findings of review 47 are not taken and the table says why.

**B.** `ChoiceSplit.lean`: six new declarations under `#print axioms`, each printing
`[propext, Classical.choice, Quot.sound]`.

| part of the dispatch | declarations |
|---|---|
| the split in expectation | `CS.split_expectation` (finitely many outcomes under any weighting: the identity outcome by outcome, then linearity) |
| the instance of A.3's example | `CS.Instances.fair`, `flipW`, `random_worths` |
| the appraisal instance on the declared scale | `CS.Appraisal.scaleT`, `declared_scale` |

Comment-only edits: the docstrings of `CD.Necessity.selection_bias`, `pay_range`,
`harm_bought`, `claims_instance`, of `RM.Necessity.pooled`, `excl_needed`, `comparator`, of
`CS.Instances.forced` and `offer_mistaken`, and the headers of the three files, each brought to
what its declaration checks and to the statement's section numbers. No statement or proof of
an existing declaration changed.

**C.** `run.py`: 110 checks, 0 failing. A section I has thirteen: nine `r47.*` and four
`cases.*`, of which `cases.figures` replaces the check of that name with the row sums of the
complete figures; the
descriptions of 40 earlier checks carry the statement's present section numbers.
`VERIFICATION.md` is brought to the rewritten numbering, the new declarations and checks.

**D.** `DECISIONS.md`: `2026-12-03--one-vocabulary` (agent-decided, reversible), which also
records the withdrawal of `open--case-test-seventh-case` from *Awaiting the author*. The
definition node at version 5, item 182 at version 2, the concept, `CURRENT.md`, the round's
verdict in `state/rounds.json`, and the pointers of 12.3.

### 12.2 Deviations, and corrections to the dispatch

Deviations:

1. **Order.** The suggested order, with two changes: the claims against a reference act that
   varies by decision are stated once, in sections 5 to 7, through the cells of a decision;
   and the two in-fact forms are compared inside section 8.
2. **A fifth form of status** appears twice, *on paper; put to no review*: that an independent
   draw meets (RAND) almost surely (§8.1), and that prices by act give the cells' calibration
   where the tests are closed under the reference-act indicator (§5). No review passed either,
   and the dispatch's four statuses would have had one of them claim a review.
3. **The Lean's closure condition** is reported in §5 as more than the statement's test class
   has: `CD.ClosedUnder` asks closure under every Lipschitz function of the two prices, and
   the statement's class is closed under the computable multipliers the proofs use. Neither
   reader raised it in this form; review 47 asked for the multipliers to be specified.
4. **`CD.LossChange.degrades_iff` and `ED.Menu.Degrades`** are described as about a positive
   forecast on the family of 2 December, which contains its choice quantity and so is wider
   than "degrades her judgment". The names are unchanged; statements and proofs there are
   outside the dispatch.
5. **The division of the sixteen manipulation cases not counted** into eight, seven and one,
   which the second follow-up's dispatch gave, is not in §16: the complete figures give eight
   "cannot say" and eight not counted and do not say how the earlier division falls across
   them. The six non-manipulation cases counted keep their division into three and three.
6. **Checks beyond those the dispatch lists**: `r47.split.expectation`, `r47.window` (audit
   finding 9), `r47.payclip`, `r47.optionset`, `r47.hover`, `r47.transient`, `r47.neither`,
   `cases.kinds`, `cases.agreement`, `cases.monotone`. The description of `r40.present` no
   longer cites a limit: the statement's limit 14 says only what a loss at the decision of his
   act enters.
7. **Item 182** moves to version 2, its deliverable and entry citing §16 and "estimate term",
   and its entry no longer assigning the three imposed-cost cases to lost opportunity. Each of
   the two re-versioned nodes has a new estimate (`claude-fable-5-2-044`, `-045`).
8. **The statement of 2 December**: its head paragraph's three pointers; "Theorems 1 and 2
   hold for any family of quantities" becomes the non-negative family of Theorem 1 and the
   non-negative index of Theorem 2; a sentence relates its honest set and its family to the
   present vocabulary.
9. **The wiki is unchanged.** It cites no section of the statement. Its paragraph on the
   account is in the vocabulary of the statement at `14ad75f3`, to which its links are pinned.
10. **This report's earlier sections** keep the section numbers they were written with where
    they narrate what a follow-up added; three pointers a reader would follow are renumbered.
11. **The concept's title, the node ids and the Lean names** keep "estimates"; the statement's
    title and prose say "judgment".
12. **`README.md`, the round's `PROVENANCE.md`, the root `PROVENANCE.md` row and the frame
    node's `work` list** were updated, which the dispatch does not list. The entry
    `open--what-a-good-reference-contains` has its pointer renumbered and is otherwise as it
    was.

Corrections to the dispatch: none to a figure, a path or a count. Every row of the case-test
table sums to 159 and to 74; the four kinds total 143 and their counted cases 134; 134 and 9
are the last row's 143. Every path and declaration the dispatch names resolved.

### 12.3 The record

Sections of `STATEMENT.md`, as cited in sections 1 to 11 of this report and now:

| then | now |
|---|---|
| §1, §3, §4, §5, §6, §7 | the same numbers |
| §2 | §2.2 to §2.4 |
| §8 | §11 |
| §9 | §2.1 (the reference policy), §2.4 (forecasts at a horizon), §5 (cells), §7 (the claims), §3 (the uncharged act) |
| §10 | §8.1 to §8.3 |
| §11 | §8.4 |
| §12; its limits 1 to 6 | §13; the same numbers |
| limits 7, 8, 9, 10, 11, 12, 13 | limit 2 with §11, limit 7, limit 10, limit 12, limit 13, limit 14, limit 15 |
| limits 14, 15, 16, 17 | limits 16, 17, 18, 21 |
| §13 | §14 |
| §14, §15, §16, §17 | §10, §9, §15, §16 |

Documents whose pointers by section number were brought to the present numbering:

| file | what changed |
|---|---|
| `VERIFICATION.md`, `REVIEWS.md`, `CURRENT.md`, `run.py` in the round directory | every section and limit number |
| the three Lean files | the headers and three docstrings |
| `graph/nodes/degrading-her-estimates-definition.md` | Source: §2, §3, §§9 and 10; Notes: §15, §16 |
| `graph/nodes/degradation.two-arm-contrast.bridge.md` | Source: §8 |
| `graph/nodes/item-170.md`, `graph/nodes/item-182.md`; `ATTENTION.md`, rendered | §2.1; §16 and §15 |
| `…/2026-12-02-degrading-her-estimates/STATEMENT.md` | §2.1, §8 |
| `DECISIONS.md`, *Awaiting the author* | §2.1 |
| this report | 10.4, 11.3, 11.4 |

The bridge nodes of `degradation.selection-lemma` and `degradation.realised-net-change` cite
§6 and §7, Claim 3, which keep their numbers. The dated entries of `DECISIONS.md` and the
events of `graph/events/` keep the numbers they were written with.

Other changes to the record: `state/concepts.json`, the blurb of
`not-degrading-her-estimates` in the vocabulary of §3, with the case test's figures in place
of "nine cases in ten"; `state/rounds.json`, the verdict as `CURRENT.md` has it;
`state/views/*`, regenerated. Map: no node added; three changed (the definition, version 5;
item 182, version 2; the frame, one `work` pointer, version unchanged); two estimates added.

Component verdicts added to §5:

| component | verdict | stands for it; reopens when |
|---|---|---|
| the split in expectation; the table in which the estimated-worth form and his forecast of the realised split part; the appraisal instance on its scale | closed | `CS.split_expectation`, `CS.Instances.random_worths`, `CS.Appraisal.declared_scale`, unregistered; the `lean` job fails on the file |
| the vocabulary; the statement's order and status marks | living note | `DECISIONS.md`, `2026-12-03--one-vocabulary`, agent-decided |
| the definition against the literature's cases | living note | `STATEMENT.md` §16; the checks `cases.*` recompute row sums of reported figures and no coding |

### 12.4 What the third follow-up does not establish

- That the rewritten statement is accurate as a whole. The audit and review 47 read the text
  at `b3ab79f5`; no reader has read this one. Where a finding is answered, the answer is the
  executor's.
- The two remarks marked *put to no review*.
- That the Lean theorems apply to a class of efficiently computable tests. They are stated
  for a class closed under every Lipschitz function of the two prices; that their proofs use
  only the multipliers the statement lists is read from the proofs and is in no declaration.
- (LIN). It is an assumption; `CD.LossChange` has it over a finite weighting with worths his
  act does not change, and nothing links it to the prices of a `Setting`.
- Any link between `CS` and a `Setting` or a `TwoArm`. That Claim M1 applies to her shortfall
  and to one less the best worth available rests on the coordinates being forecasts of those
  realised losses from cell prices, which no declaration exhibits.
- Anything about the case test beyond arithmetic on the figures the dispatch gives. The
  executor did not see the cases. The question coded was the simpler form; "degrades her
  judgment" as §3 now defines it was put to no coder.
- That the finite tables are instances of the structures the theorems are about. Each is the
  arithmetic its docstring names.
- The wiki in the present vocabulary.
- The two estimates are the executor's, from the content of the nodes; no human has revised
  them.

### 12.5 New names (all provisional)

Lean: `ChoiceSplit.split_expectation`; in `Instances`: `fair`, `flipW`, `random_worths`; in
`Appraisal`: `scaleT`, `declared_scale`.

Vocabulary: *estimate term*; *degrades her judgment*; *her acting against her own rating*;
*charged family*; *uncharged*; *reference branch*; *cell* for the two-way division of a
decision's acts; (LIN); the status marks *Lean*, *Lean, finite table*, *on paper*,
*illustration*.

Identifiers: the decision anchor `2026-12-03--one-vocabulary`; the checks `r47.*`,
`cases.kinds`, `cases.agreement`, `cases.monotone`.

### 12.6 Gates

Python 3.13. `tests/run.py`, the map checker, the state check, the registry checker, the wiki
checkers and the site build ran on the tree of this section's commit less this table; the Lean
build and the axiom audit ran on the tree of `1fe651b5`, whose Lean files are the same.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 110 checks, 0 failed |
| `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ReferenceMeasurement Workspace.Deference.Contrib.ChoiceSplit` | built at the first attempt, 3780 jobs, no error, no `sorry`; no warning in `ChoiceSplit.lean` or `ReferenceMeasurement.lean`; one in `CalibratedDegradation.lean`, on a section variable unused in `Priced.selection_act`, at a declaration this follow-up did not change |
| `python3 tests/audit_axioms.py` | 5143 results across 140 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/run.py` | ALL GREEN, 83 projects, at the first run; this round's runner passes |
| `python3 -m checkers.graph --root .` | OK, 2733 nodes, 2648 events; the three regenerated files committed; one warning, on decision anchors no node points at, which the branch had before |
| `python3 -m checkers.workspace_state --check` | valid: 222 modern claims, 138 rounds, 193 priorities |
| `python3 -m checkers.run` | passes: 117 entries, none added |
| `python3 -m checkers.wiki_links` | clean over 33 pages |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages, 3 bindings |
| `python3 site/build.py` | built, 3960 paths, 0 unresolved |

Not run locally: the pull-request-only gates (`path_gate`, `dco`, `attribution`, `lean_scope`,
`round_records`), which CI runs on the pull request; and a full `lake build` of every file,
which the `lean` job runs.

### 12.7 Outstanding maintainer actions

These replace 11.7. Its action 3 is withdrawn: the seventh case is a "cannot say".

1. **Merge pull request #153**, or decline it. Auto-merge is off.
2. **Decide what a good reference policy should contain**: `DECISIONS.md`, *Awaiting the
   author*, `open--what-a-good-reference-contains`. It turns on which duties of initiative
   belong inside the zero point; what counts as lost opportunity depends on the answer.
3. **Keep the branch `round/2026-12-03-in-fact-calibration` after a squash merge**, or re-pin
   the five links of `wiki/Legitimacy.md` that point at commit `14ad75f3` to the merge commit:
   `checkers/wiki_links.py` requires a pinned commit to be reachable from a ref.
4. **When squashing, carry the pull request's Model attribution section** into the commit
   message.
5. **Items 172, 175 and 179**: set `item_status: closed` on their nodes if the registration at
   merge is taken to close them, then `python3 -m checkers.attention_render --write`.
6. **Pull request #151** files items whose `maintainer_order` this round was told to stay
   clear of; if two item nodes collide after both merge, renumber one set.

## 13. After the third follow-up: review 48 and the dispatching session's edits

Generator: the dispatching session (Claude Fable 5.2, Anthropic), 3 December 2026; review status
`ci-only`.

The rewritten statement was put to a second outside read (`intake/reviews/BRIEF-48.md`,
`REPLY-48.md`). It found no claim that fails under its hypotheses and a set of local changes of
wording and quantification, which the dispatching session made in `STATEMENT.md`;
`REVIEWS.md` maps each to its place. One is more than wording: the charged family is now stated
to be a fixed finite list of coordinates, and the rating term of an option absent on one branch
is outside it, no value for it being declared (§3, limit 16). No Lean, test, registry entry,
item or node changed.

**Not shown.** The edited statement has been read by no reviewer after these edits. Two requests
of review 48 were not taken (`REVIEWS.md`).

**The frame's goals (dispatching session, same date).** CI's `python` job has failed on this
branch since the first follow-up at `checkers.tests.test_graph.Scale.test_scale`, whose memory
bound of 500 MB read 471 MB at `96b85743` and 740 MB from `afb4e28d` on. Locally the same test
reads about 40 MB and passes. A trial that moved the frame's five registered results from
`roots` to `holds` (commit `63dd4d88`) read 761 MB and is reverted: the figure does not follow
the number of the frame's goals. The test spawns one child and reads `RUSAGE_CHILDREN`; on
Linux a child that is forked and then executes reports at least its parent's resident memory at
the fork, so what CI reads is the test runner's own footprint at that moment, not the child's.
The test is not edited here. Filed for the maintainer under *Outstanding maintainer actions*:
the bound, or what the test measures, is a change to the checker.

## 14. Outstanding maintainer actions (added by the dispatching session)

7. `checkers/tests/test_graph.py`, `Scale.test_scale`: decide between raising the bound of
   500 MB and measuring the child's own memory (for instance by spawning it from a small
   launcher process, so that the memory it inherits at the fork is the launcher's). Until one
   is done the `python` job fails on this branch and pull request #153 cannot merge.
   **Done on the maintainer's word, same date:** the derivation runs under a launcher that
   reports its peak; the bound is unchanged (`DECISIONS.md`,
   `2026-12-03--scale-test-measures-the-derivation`).
