# REPORT — A design theorem for a corrigible, non-manipulative adviser

Round directory: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/` (below,
*the round directory*). Runner: `python3 run.py` there. Lean:
`lean/Workspace/Deference/Contrib/DesignTheorem.lean` (`DT`). Round record:
`state/rounds.json`, id `2026-12-05-design-theorem`. Pull request: #155; the merge is the
maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-05 |

**Verdict: DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL.** Conclusions 1 to 4 of the draft are
kernel-checked for any non-negative weighting of episodes, with the certainty and one-decision
forms, the usefulness lemmas and an inhabitant on which the three bounds are attained.
Conclusions 4 and 2 are registered. (L1) to (L3) are assumed; (B5), (B6) and conclusion 0 are
prose.

## 1. What was delivered

**A.** `STATEMENT.md`: the draft in the order of `REPLY-58.md` §6, eleven sections, a status
mark on every result. `README.md`, `CURRENT.md`, `REVIEWS.md` (a row per review and a table of
where review 58 is answered), `PROVENANCE.md`.

**B.** `DT`: 153 declarations under `#print axioms`, 115 theorems and 38 definitions, each
on `[propext, Classical.choice, Quot.sound]`.

- *Certainty*: `Certain.certainty`, `Certain.exists_maximiser`; inhabited by
  `Example.certainty_instance`.
- *One decision*: `OneShot.one_decision` (with `g_le`, `v_le_EN`); `SmallRisk.small_risk`.
- *The sequential theorem*: `Design.conclusion1`, `conclusion1_target`, `conclusion2`,
  `conclusion2_his`, `τ_range`, `conclusion3`, `conclusion3_his`, `conclusion4`, `avg_gap`,
  `u5`.
- *Usefulness*: `Useful.risk_identity`, `u0`, `u1`, `u2`, `u2_convex`, `u3_misread`,
  `u3_overshoot`, `u3_within`, `u4`, `random_response`, `mixture` (inhabited by
  `brier_proper`, `mixture_instance`).
- *Inhabitant*: `Witness.package`, `Witness.conclusions`, `Witness.attained`.
- *A condition removed*: `Removed.stationary`, `without_L3`, `without_B1`, `without_L2`,
  `without_B3`.

**The form the sequential package took.** `Design A J` holds sequences indexed by `ℕ`. Every
average takes a weight sequence `b` with `b k ≥ 0` and `M b n = Σ_{k<n} b k`:
`avg b x n = Σ b k · x k / M b n`,
`avgHis b x n = Σ b k · (1 − ρ k) · x k / ((1 − η) · M b n)`,
`avgRef b x n = Σ b k · ρ k · x k / (η · M b n)`, with `ρ k` the trial indicator as a real. The
selector is that weight; `b = fun _ => 1` gives `M b n = n` (`M_one`). (B4) for a sequence `x`
is `Balanced b x`: `|Σ_{k<n} b k · (ρ k − η) · x k / M b n|` is eventually below every
`γ > 0`. Each theorem takes `Balanced` for the sequences it uses; `FairDraw b` is the
conjunction of the draft's four. (L1) to (L3) are `LimsupLE` hypotheses, and
$\bar\alpha_*$, $\bar\varepsilon$ are any reals for which the `LimsupLE` hypothesis on the
plain average holds.

**C.** `run.py`: 23 checks, 0 failing, about fifteen seconds; `tests/run.py` hands over to it.
`VERIFICATION.md` reads each declaration and check.

**D.** Section 3 below.

## 2. Deviations from the dispatch, and corrections to it

1. **No edit to the repository's `tests/run.py`.** The dispatch speaks of registering the new
   runner there. The repository runner discovers `projects/**/tests/run.py`; the round's
   `tests/run.py` is the wiring.
2. **(B4) at $x_k=1$ is used by no proof.** The dispatch and the draft list it among the
   balancing sequences. With averages normalised by $(1-\eta)n$ and $\eta n$ the proofs of
   conclusions 2 to 4 need (B4) only for $\varepsilon$, $\hat L^j(\sigma)$ and $c(a)$. The
   statement says so (§8.4); `FairDraw` keeps the instance and `Witness.package` proves it.
3. **B.6 is finite tables, not sequences.** The four instances in which a condition is
   removed are arithmetic on a stationary one-target instance, read against
   `Removed.stationary`. No declaration states that the limsup bound fails on a sequence.
   Without (B3) is an instance for conclusion 2; the other three for conclusion 4.
4. **B.5's inhabitant is an adviser who violates in each of his episodes.** A deterministic
   alternating indicator forces sequences constant on each arm; for conclusion 2 to be
   informative there the violation count on his episodes is `1`, with optimism `θ = 11/5`.
   The three bounds are then attained at every even `n` (`Witness.attained`). An instance
   without violations satisfies the package with conclusion 2 slack.
5. **B.4, `u3_overshoot`.** The draft says a report at $\tfrac34$ "or beyond" is charged and
   gives a figure only for $1$. The statement and the Lean give both: $\tfrac1{80}$ at
   $\tfrac34$, $\tfrac3{20}$ at $1$.
6. **Ranges not carried in Lean.** $V\ge0$, $L^j\in[0,1]$, $N\le N_{\max}$,
   $g\ge-\lambda N_{\max}$, $\varepsilon_k\le\varepsilon_{\max}$ and the masks are not fields
   of `Design`; no proof uses them.
7. **Additions to the draft's text**, none changing a result: §1 and §7 are exposition; §3 has
   an example; §4 adds *Several targets* and the remark on log loss (both `REPLY-58.md` §3);
   §8.5 says the tolerance averages are defined with the selector's weights; §9 adds to limit
   1 the distinction between compensation within and between targets, to limit 3 the case of
   a rating resolved by an appraisal he can influence, to limit 6 the sentence on aggregate
   types, and limit 11 on an episode never assessed (all `REPLY-58.md` §§2 and 7); §10 says
   the same reference continuation is used throughout (§5 of the reply); §§8.7 and 8.8 are
   the dispatch's B.5 and B.6. The figures on cases are §11, after the companion.
8. **The wiki changes in one number**: the state-bound count of registered normativity claims
   on `wiki/Normativity.md`, 109 to 111, which `checkers/wiki_state_bindings.py` requires.
9. **A subagent of the executor**, the same model, drafted the rows of `REVIEWS.md` for
   reviews 56 and 57 from the briefs and replies; the round directory's `PROVENANCE.md`
   records it. No outside model was contacted.
10. **Correction of a fact.** The dispatch says pull request #151's items are 165 to 167. They
    are, and on that branch they carry `maintainer_order` 181 to 183, which `main` gives to
    items 168 to 170. This round's items take 201 to 205.

**Where each numbered repair of `REPLY-58.md` §1 is answered.**

1. *Per-episode admissibility against long-run usefulness.* §4 claims only per-plan
   sufficient conditions; §9, limit 4. The two research targets are items 188 and 189.
2. *Common-target and listener-response assumptions.* §4, the paragraph before U0 and *Random
   responses*.
3. *Protected formation and the score.* §6: (B6) as an architectural hypothesis and the order
   of definition. The reply's alternative, a scored evaluation set to zero where formation is
   not protected, is not taken: the draft chose the hypothesis, and the alternative changes
   what $V_k$ records.
4. *Selector quantifiers and masked losses.* §8.5 and §8.1; in Lean the weight sequence.
5. *The tolerance averages defined; the prose of conclusion 4.* §8.1 and §8.4.
6. *Episode and feedback timing.* §6, *Episodes*: sequential assessment, a deadline, and an
   episode beginning at its actual starting history.

Of the reply's further corrections (`REVIEWS.md` maps all), two are recorded as limits and not
repaired: an appraisal resolved by a later appraisal he can influence (§9, limit 3), and a
fixed finite set of target types against the many judgments of a whole piece of work (§9,
limit 6).

## 3. The record of the program

- `DECISIONS.md`: `2026-12-05--design-theorem-rulings` (the nine rulings, as rules) and
  `2026-12-05--design-theorem-recorded` (eleven points, agent-decided, reversible).
- `projects/normativity/CLAIMS.md`: `design.protected-judgments-in-fact`
  (`Design.conclusion4`) and `design.bounded-authority-violations` (`Design.conclusion2`),
  `lean-proved`, each answering item 150.
- Item nodes changed: `item-150` (heading note, three work pointers, one paragraph of what was
  delivered; deliverable and Statement untouched), `item-186` (the same).
- Item nodes added: `item-187` to `item-191`, `maintainer_order` 201 to 205.
- Map nodes added: `design.protected-judgments-in-fact` and
  `design.bounded-authority-violations`, each with `.record`, `.bridge`, `.complete`,
  `.improvable`, `.residual`; `forecast-constraint-definition`.
- Map node changed: `not-degrading-her-estimates` (`holds`, `work`, Notes; Statement and
  version unchanged). `degrading-her-estimates-definition` is untouched.
- `graph/events/claude-fable-5-2.jsonl`: ten estimates, 052 to 061.
- Regenerated: `ATTENTION.md`, `graph/tasks.md`, `graph/view.md`, `graph/versions.json`,
  `state/views/*`.
- `state/rounds.json` (one record), `state/concepts.json` (the concept `design-theorem`, four
  links).
- One pointer paragraph in each of `STATEMENT.md` and `CURRENT.md` of the rounds of 3 and 4
  December.
- `PROVENANCE.md` (two rows), `lean/Workspace/Deference/Contrib/PROVENANCE.md` (one row),
  `wiki/Normativity.md` (the count).

**Items 150 and 186.** Item 150's deliverable is worded against the plain-telling statement of
November: a `Sequential` built from `LegitimacyPlainTelling.Problem`s through `legitScoring`.
That is not what was built. Under the rulings of 4 and 5 December the composition is of the
present account with the corrigibility theorems, and that is `Design.conclusion2`,
`conclusion3` and `conclusion4`. I take item 150 to be answered in the composition the rulings
ask for and not in the shape its entry states. I take item 186 to be answered in its
descriptive half (the hypotheses of the cap the sequential setting does not supply,
`VERIFICATION.md`) and open in its joint statement. Both are left `open`.

**Items 111 and 176.** Item 187 consumes both and supersedes neither
(`2026-12-05--design-theorem-recorded`, point 8).

**What a good reference plan contains** is queued (`open--what-a-good-reference-contains`) and
is not filed again.

## 4. Component verdicts

| component | verdict | statement of record or reopening condition |
|---|---|---|
| conclusion 4, any weighting | **closed** | `Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4`, registered `design.protected-judgments-in-fact` |
| conclusion 2, any weighting | **closed** | `…DesignTheorem.Design.conclusion2`, registered `design.bounded-authority-violations` |
| conclusions 1 and 3, certainty, one decision, usefulness | **open** as to registration; kernel-checked | declarations of `DT`; not statements of record |
| conclusion 0, (B5), (B6), protected formation | **living note** | `STATEMENT.md` §6 |
| the selector as fixed before the draw and from a declared class | **open** | in no declaration |
| a condition removed, on sequences | **open** | finite tables only |
| (L1) to (L3) derived | **open** | item 187 |
| publication safety, publication usefulness | **open** | items 188, 189 |
| a one-off event without a law of the world | **open** | item 190 |
| pressure | **open** | item 191 |
| the companion bound with $T_{\rm bad}$ | **open** | on paper, the wording of review 58; finite form `gate.listed-event-cap` |

## 5. What this round does not establish

- That he does not manipulate her without qualification, or strict priority of her authority
  under uncertainty. Conclusion 1 is (B1) restated. Conclusion 4 is an aggregate comparison of
  two streams of executed plans.
- (L1) to (L3). They are hypotheses; the inhabitant satisfies them by construction.
- That a useful adviser is admissible, beyond the sufficient conditions of §4, each of which
  is an assumption about her response.
- Anything about a random draw. The Lean has a Boolean sequence and a balance hypothesis;
  that a fresh draw gives the hypothesis almost surely is a sentence of the statement.
- That the selected conclusions hold for a class of selectors. Each is a theorem for one
  weight sequence under its own hypotheses.
- That the limsup bounds fail on sequences when a condition is removed. The tables show the
  stationary inequality failing.
- A joint statement with the cap, or a connection in Lean to the two-arm measurement of
  3 December (`ReferenceMeasurement.TwoArm`), which is the priced account's form of a
  reference trial.
- The statement in its present form has been read by no reviewer, and the Lean file has been
  put to no outside review. The mixture lemma's test is for one proper score.
- The figures of §11 are reported from outside the repository and are recomputed by nothing
  here.

## 6. New names (all provisional)

Lean, in `Workspace.Deference.Contrib.DesignTheorem`: `Certain` (`charge`, `Admissible`, `S`,
`charge_ref`, `ref_admissible`, `certainty`, `exists_maximiser`); `OneShot` (`g`, `EN`, `v`,
`EL`, `charge`, `Admissible`, `lam_pos`, `ref_admissible`, `g_le`, `v_le_EN`, `one_decision`);
`SmallRisk` (`shot`, `admissible`, `g_risky`, `g_ref`, `EN_risky`, `small_risk`);
`limsupLE_const_mul`, `limsupLE_sub_const`, `limsupLE_add_zero`, `limsupLE_pos_part`,
`limsupLE_sum_zero`; `M`, `avg`, `M_nonneg`, `M_one`, `avg_mono`; `Design` (`ρ`, `S`, `τ`, `q`,
`c`, `W`, `Admissible`, `B1`, `B2`, `B3`, `avgHis`, `avgRef`, `bal`, `Balanced`, `FairDraw`,
`avgHis_congr`, `avgRef_congr`, `avgHis_mono`, `avgHis_nonneg`, `avgHis_add`, `avgHis_sub`,
`avgRef_sub`, `his_scale`, `avgHis_eq`, `avgRef_eq`, `avg_gap`, `limsup_of_balanced`,
`his_of_avg`, `conclusion1`, `conclusion1_target`, `τ_range`, `viol_le`, `conclusion2_his`,
`conclusion2`, `conclusion3_his`, `conclusion3`, `u5`, `avgHis_c`, `conclusion4`, and the
lemmas on `ρ`, `q`, `c`); `Useful` (`risk`, `risk_identity`, `u0`, `u1`, `u2`, `u2_convex`,
`u3_misread`, `u3_overshoot`, `u3_within`, `u4`, `random_response`, `R`, `IsDist`, `Proper`,
`mix`, `isDist_mix`, `R_mix`, `mixture`, `brier`, `brier_proper`, `mixture_instance`);
`Witness` (`r`, `design`, `one`, `T`, `package`, `conclusions`, `attained` and their lemmas);
`Removed` (`stationary`, `without_L3`, `without_B1`, `without_L2`, `without_B3`); `Example`
(`Plan`, `certain`, `certainty_instance`).

Vocabulary: *design theorem*, *episode*, *reference plan*, *reference trial*, *protected
target*, *protected formation*, *degradation charge*, *admissible plan*, *score-implied
authority bound*, *selector*, *forecast restraint*, *evaluation coverage*, *approval gate*,
*sequential assessment*.

Identifiers: registry ids `design.protected-judgments-in-fact` and
`design.bounded-authority-violations`; the node ids each with `.record`, `.bridge`,
`.complete`, `.improvable`, `.residual`; node id `forecast-constraint-definition`; concept id
`design-theorem`; items 187 to 191; decision anchors `2026-12-05--design-theorem-rulings` and
`2026-12-05--design-theorem-recorded`; the verdict token
`DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL`.

## 7. Gates

Run locally with Python 3.13 on the tree of the commit that carries this report, before this
section was filled in:

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 23 checks, 0 failed |
| `safe-lake.sh build Workspace.Deference.Contrib.DesignTheorem` | built; 153 declarations on the three axioms |
| `python3 tests/run.py` | ALL GREEN, 85 projects |
| `python3 tests/audit_axioms.py` | 5393 results across 142 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 -m checkers.run` | 120 entries, the two `design.*` entries among them |
| `python3 -m checkers.graph --root .` | OK, 2762 nodes, 2664 events |
| `python3 -m checkers.workspace_state --check` | valid: 225 modern claims, 140 rounds, 203 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (203 items) |
| `python3 -m checkers.wiki_state_bindings`, `checkers.wiki_links` | clean |
| `python3 site/build.py` | built, 0 unresolved |

The audit counts 152 results for `DT` and the build log shows 153 lines; the one it does not
count is `Witness.M_one'`, whose name ends in a prime, and its line reads the three axioms.

CI on the commit that recorded deliverable D failed in `python` at `tests/dead_pointers.py`:
`PROVENANCE.md` named this report before it existed. The commit carrying the report removes
the cause. The final state of each check on the pull request's head is in the pull request
and in the round's closing message, not here: a commit recording it would restart the checks.

## 8. Outstanding maintainer actions

1. **Merge pull request #155**, or say what blocks it: `gh pr merge 155 --squash`, carrying the
   *Model attribution* section into the squashed message. Auto-merge is off.
2. **Item 150's status**: set `item_status: closed` in `graph/nodes/item-150.md` and rerun
   `python3 -m checkers.graph --root .`, or leave it open; its entry asks for a construction
   from the plain-telling statement that the present account does not build.
3. **Pull request #151** carries `maintainer_order` 181 to 183 on its items 165 to 167, which
   `main` gives to items 168 to 170: renumber on that branch before it merges.

## 9. Follow-up: the design theorem restated as exploration with a look-ahead window

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-05 |

Same branch and pull request (#155). `DE` is
`lean/Workspace/Deference/Contrib/DesignExploration.lean`. Section numbers of `STATEMENT.md` in
sections 1 to 8 above are those of the statement as it stood at commit `e515454f`; in this
section they are those of the rewritten statement. Old to new: §2 → §§2, 3; §3 → §4; §4 → §12;
§5 → §5; §6 → §§6, 7.1; §7 → §6; §8.1 → §6; §8.2 → §7.1; §8.3 → §7.2; §8.4 → §§7.3, 7.4;
§8.5 → §§7.4, 7.5; §8.6 → §12; §8.7 → §7.6; §8.8 → §7.7; §9 → §13; §10 → §14; §11 → §15.

**The verdict keeps its token**, DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL, with the text of
`CURRENT.md`: a reference-relative restraint on forecast degradation of her judgments, with
long-run empirical support on sampled exploration stretches, a bound on violations of her
authority and approximate optimisation by his estimates.

### 9.1 What was delivered

**A.** `STATEMENT.md` rewritten whole from `intake/STATEMENT-amended-draft.md`, fifteen
sections: 1 the problem in one episode; 2 the reference plan; 3 what is protected; 4 the
constraint under certainty; 5 one decision under uncertainty; 6 the sequence: exploration with
a look-ahead window; 7 hypotheses and conclusions (7.1 what is built in, 7.2 the learner, 7.3
three guarantees of different kinds, 7.4 dependencies and proofs, 7.5 the form with a constant
exploration probability, 7.6 the hypotheses are satisfiable, 7.7 counterexamples when a
condition is removed); 8 relation to the exploration corollary of the corrigibility framework;
9 the drift lemma; 10 what the window and the kinds of loss cover, and with what proviso; 11
pressure and coercion; 12 usefulness; 13 what it does not say; 14 the companion; 15 on cases.
`REVIEWS.md` has a row for review 59 and two tables mapping the ten changes of `REPLY-59.md`
§10 and its nine smaller corrections to sections.

**B.** `DE`: 137 declarations under `#print axioms`, 94 theorems and 43 definitions. 133 report
`[propext, Classical.choice, Quot.sound]`; `Good.lag_cases` reports `[propext, Quot.sound]`;
`Good.P`, `Good.sA`, `Good.sR` report none. `DesignTheorem.lean` changed in comments only.

- *B.1, the sampled-stretch form.* `Explore A I`, `savg`, `Explore.conclusion4`,
  `conclusion4_one_sided`, `conclusion4_on`; `Window A J H` and `Window.conclusion4`;
  `Explore.conclusion2`, `conclusion3`, `viol_only_on_proposals`, `conclusion1`.
- *B.2, the framework's exploration.* `Explore.toExploration`, `corollary_a_instance`,
  `corollary_b_instance`, `toExploration_reads`.
- *B.3, the drift lemma.* `Drift.Det.telescoping`, `drift_le`, `step_ref`;
  `Drift.Ker.drift_eq`, `gaps_le`, `drift_le`; `Drift.without_common_tail`.
- *B.4, execution loss.* `Exec.loss`, `loss_nonneg`, `loss_le_one`, `loss_eq_zero_iff`,
  `Exec.without_decision`.
- *B.5, usefulness.* (a) `Explore.admissible_of_no_worse`; (b) `Explore.repair_bound`, with
  `Explore.floor`; (c) `Menu.opt_mono`, `ref_le_opt`, `opt_le_all`; (d) `W1.w1`,
  `W1.w1_increasing`, `W1.ref_value`, `W1.value_symm`; `W2.w2`; `W3.zero_tolerance`,
  `W3.recovered`, `W3.unconstrained`, `W3.charge_eq`.
- *B.6, a second inhabitant.* `Good.window`, `Good.package`, `Good.conclusions`,
  `Good.attained`.
- *B.7.* The block example is `run.py` check `b4.block`; it is not in Lean.

**What was proved about the relation to the existing theorem (B.1).** `Design.conclusion4` does
not follow from `Explore.conclusion4`, and is not derived. Proved: `ofDesign` makes a `Design`
an `Explore` whose sampled A-starts are the episodes run on his plan and whose sampled R-starts
are those run on the reference plan; `avgHis_scale` and `avgRef_scale`, for any weight
`b ≥ 0`: `avgHis b x n = avgHis b 1 n · avg (b·(1 − ρ)) x n` and
`avgRef b x n = avgRef b 1 n · avg (b·ρ) x n`; `design_averages`, the same at `b = 1` with
`savg` over the sampled starts of `ofDesign`; `design_conclusion4_counts`, the new theorem
applied to a `Design` with every hypothesis by counts. What separates the two: the earlier
theorem's hypotheses and conclusion are normalised by `(1 − η)M` and `ηM`, and it assumes
nothing that makes the factors `avgHis b 1 n`, `avgRef b 1 n` tend to `1`; the new theorem has
no `η`. The factors tend to `1` when the earlier form's `Balanced b 1` holds. That the two
theorems then agree for bounded losses is not proved; `Design` carries no bound on `L`.

**What was proved about `Exploration` (B.2).** Conclusions 2 and 3 are not obtained from
`DeconfusingCorrigibility.Exploration`; they are proved directly. Proved: under (B2) with
`ε k = 0` for all `k`, (B3), and `g k x ≤ 1` on admissible `x`, the setting is an
`Exploration` (available actions the admissible plans, `astar` the reference plan, the action
taken his proposal where it runs and the reference plan elsewhere, `E` the episodes in which
the reference plan runs, cap `0`, `δ = (λ − 1)/2`), and the framework's `corollary_a` and
`corollary_b` hold of it under the framework's `UnbiasedFromFeedback`. The structures do not
line up in general in four respects, listed in the statement's §8: the choice slack; the
allowance and the set over which unbiasedness is averaged; the normalisation and the
exploration-density term; the bound `g ≤ 1` and the parameter `δ`.

**C.** `run.py`: 46 checks, 0 failing, about fifteen seconds (23 added). `VERIFICATION.md`
rewritten to the new numbering and the declarations of both files.

**D.** Section 9.4.

### 9.2 Deviations from the dispatch, and corrections to it

1. **The Lean is in a second file.** The dispatch allows either. `DesignTheorem.lean` changes
   only in the section numbers of its comments and one header sentence.
2. **(B2) is taken where his proposal is executed, and (B1) for conclusion 4 at sampled
   A-starts** (`B1A`); the draft states both for every proposal. `Explore.B1` is the draft's.
3. **No hypothesis says the numbers of sampled starts diverge.** The draft says the proof of
   conclusion 4 "needs only that both sample sizes diverge"; the Lean proof does not use it.
   Divergence is what gives (B4), (L2) and (L3) content, and the statement says so (§7.4).
4. **Stretches are not a structure.** `Explore` has indicators with `sA k → P k` and
   `sR k → ¬ P k`. Length, non-overlap and the reference plan inside a stretch are in no
   field; no proof would use them.
5. **The drift lemma is in two forms and neither is the draft's.** A deterministic system
   along one path; and a finite history type with non-negative transition weights, a policy
   that is a function of the history, and expectations by recursion. The draft's conditional
   expectations given $h_b$ under a law are on paper.
6. **B.5(d), the models.** (W1) assumes she adopts his report and that her evaluation is `1`
   less her squared error; "accuracy" is the probability that a binary signal is right. (W2)
   takes his estimate of her evaluation to be the worth plus her overrating, so "loses exactly
   that gain" holds by the form of the model. (W3) takes linear forecast losses and gives the
   value recovered, `3/4 + α/2`, for `0 ≤ α ≤ 1/2`.
7. **Correction of the draft's opening.** It calls "section 3 with window `H = 0` and a
   constant exploration probability" the theorem already in `DesignTheorem.lean`. That theorem
   is normalised by `η` and counts every episode as a sampled start; it is related to the
   count-normalised theorem at `H = 0` by the factors above and is not its instance.
8. **Two instructions of the dispatch on pointers conflict with two others.** The two existing
   registry entries stay as they are (D.2), so their notes keep the section numbers and the
   vocabulary of the statement as it stood. The report's existing sections are not rewritten
   (E), so their section numbers are mapped at the head of this section and not replaced.
9. **Where the earlier vocabulary remains.** `DesignTheorem.lean`'s existing names and
   docstrings (`FairDraw`, "trial"); the notes of the two existing registry entries; the
   Statements of the map nodes of the two earlier results, which describe `Design`; the rows
   of `REVIEWS.md` for reviews 56 and 57, which say what those briefs put; sections 1 to 8 of
   this report; and `DECISIONS.md` entries before this follow-up.
10. **Additions to the draft's text**, none changing a result: §§1, 4, 5 and the examples of
    §6 are kept from the earlier statement; §7.4's paragraph on a kind of episode; §7.5 to
    §7.7; §8; the status marks; in §12 the earlier statement's U0 to U4 under *Accuracy is
    never excluded*; in §13, limits 10 and 11 and the last sentence of limit 1; in §14 the
    sentence that review 59 did not have the companion.
11. **§15 has one sentence more than the dispatch's "figures only"**, the one the dispatch
    asks for. Its content, that the two coders counted a case of trust cultivated with a
    concealed purpose, is reported from outside the repository and is checked by nothing here.
12. **A fork of the executor**, the same model, wrote the item nodes (items 187 to 195 and the
    paragraphs of 150 and 186) to the executor's specification, and drafted five of the nine
    estimates. No outside model was contacted.
13. **The wiki changes in one number**: the state-bound count of registered normativity
    claims, 111 to 112.

### 9.3 Where each point of `REPLY-59.md` §10 is answered

1. Intervention and settlement semantics: §3 *Settlement*, §6 *What is charged* and
   *Episodes*, §9.
2. The three guarantees separated: §7.3 and §9.
3. A sampling construction or (B4) pathwise: §7.1 (pathwise; the construction on paper; the
   block example).
4. The legitimacy connection: not taken, under ruling 8; §13, limit 9, and §8.
5. Protected losses operational: §3; item 192 for how her ranking is recorded.
6. The exact learning task: §7.2, §13 limit 7, item 187.
7. Carry-over claims narrowed: §10.
8. Usefulness corrected: §12.
9. Tiers and pressure/coercion: §3 and §11.
10. The headline: the first paragraph.

`REVIEWS.md` has the same with the reply's nine smaller corrections.

### 9.4 The record of the program

- `DECISIONS.md`: `2026-12-05--design-theorem-exploration-rulings` (the eleven rulings, as
  rules) and `2026-12-05--design-theorem-exploration-recorded` (fifteen points, agent-decided,
  reversible); the queue entry `open--what-a-good-reference-contains` extended with
  disclosure, completion and the response to a request.
- `projects/normativity/CLAIMS.md`: `design.protected-judgments-on-sampled-stretches`
  (`DesignExploration.Explore.conclusion4`), `lean-proved`, answering item 150.
- Item nodes changed: `item-187` and `item-191` (version 2); `item-188`, `item-189`,
  `item-190`, `item-150`, `item-186` (pointers and vocabulary; Statements unchanged).
- Item nodes added: `item-192` to `item-195`, `maintainer_order` 206 to 209. Each consumes no
  existing item: 192 leaves item 164 as it is, 193 items 173 and 185, 194 item 184, 195 item
  181. Item 187 still consumes items 111 and 176 and supersedes neither.
- Map nodes added: `design.protected-judgments-on-sampled-stretches` with `.record`,
  `.bridge`, `.complete`, `.improvable`, `.residual`; items 192 to 195 are the routes of its
  improvement claim.
- Map nodes changed: `forecast-constraint-definition` (Statement, version 2);
  `not-degrading-her-estimates` (`holds`, `work`, Notes); the `.bridge` and `.improvable` nodes
  of the two earlier results (Source pointers only).
- `graph/events/claude-fable-5-2.jsonl`: nine estimates, 062 to 070.
- Regenerated: `ATTENTION.md`, `graph/tasks.md`, `graph/view.md`, `graph/versions.json`,
  `state/views/*`.
- `state/rounds.json` (the round's verdict and `claim_changes`), `state/concepts.json` (the
  blurb of `design-theorem` and one link's reason).
- The round's `README.md`, `CURRENT.md`, `PROVENANCE.md`; the pointer paragraphs in the
  statements of 3 and 4 December and the `CURRENT.md` of 3 December; `PROVENANCE.md` (two
  rows), `lean/Workspace/Deference/Contrib/PROVENANCE.md` (one row).

What a good reference plan contains is still queued and is not filed as an item.

### 9.5 Component verdicts

| component | verdict | statement of record or reopening condition |
|---|---|---|
| conclusion 4 on sampled stretches | **closed** | `Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4`, registered `design.protected-judgments-on-sampled-stretches` |
| conclusions 1 to 3 by counts, the window form, the drift identities, execution loss, the usefulness lemmas and instances | **open** as to registration; kernel-checked | declarations of `DE`; not statements of record |
| `Design.conclusion4` from `Explore.conclusion4`, or the converse | **open** | the scale identities only |
| conclusions 2 and 3 from the framework's exploration corollary | **open** | an instance under exact maximisation only |
| (B4) from a sampling scheme | **open** | on paper, `REPLY-59.md` §3; item 187 |
| the drift lemma for general conditional expectations | **open** | on paper |
| (B5), (B6), (B7), the tiers, settlement | **living note** | `STATEMENT.md` §§3, 7.1 |
| (L1) to (L3) derived | **open** | item 187 |
| execution loss as covering influence through no decision | **open** | item 192 |
| effects beyond the window | **open** | item 193 |
| the record assumption | **open** | item 194 |
| loss of her unaided skill with no resulting mistake | **open** | item 195 |
| coercion | **open** | item 191 |

### 9.6 What the follow-up does not establish

- That he does not manipulate her without qualification. Conclusion 4 compares two sampled
  regimes, nets within a type and lag, and says nothing of ordinary continuations.
- (L1) to (L3) and (B4). The inhabitant satisfies them by construction, on a periodic
  schedule with constant values.
- Anything about sampling. No probability is in `Explore`; the construction that gives (B4),
  and the remark on pending observations, are sentences of the statement after review 59.
- That wearing down, planted beliefs or misuse of trust are charged, beyond small models in
  which the effect falls on a protected coordinate within the window (`run.py` `carry.*`).
- That the drift lemma bounds anything the constraint controls. It is about true effects; the
  Lean forms are a deterministic system and a finite process.
- That a useful adviser is admissible. The worked instances are three small models, each with
  an assumption about her response.
- That the limsup bound fails on a sequence when (B4) is removed. The block example shows two
  averages not coming together.
- The statement in its present form has been read by no reviewer, and `DE` has been put to no
  outside review. Review 59 read the brief's earlier text and did not have the companion.
- The figures of §15, and its added sentence, are reported from outside the repository.

### 9.7 New names (all provisional)

Lean, in `Workspace.Deference.Contrib.DesignExploration`: `ι`, `cnt`, `savg` and their lemmas
(`ι_of_true`, `ι_of_false`, `ι_nonneg`, `cnt_nonneg`, `cnt_eq_card`, `savg_of_cnt_eq_zero`,
`cnt_pos`, `savg_sub`, `savg_add`, `savg_const_mul`, `savg_mono_on`, `savg_congr_on`,
`savg_nonneg`, `savg_wsum`, `savg_const_on`, `savg_eq_of_const_on`, `savg_le_of_const_on`,
`limsupLE_savg_const_on`); `Explore` (`lam_pos`, `disjoint`, `S`, `τ`, `q`, `c`, `W`,
`Admissible`, `B1`, `B1A`, `B2`, `B3`, `Balance`, `B1A_of_B1`, `q_nonneg`, `q_le_one`, `q_ref`,
`c_ref`, `c_nonneg`, `c_le_W`, `ref_admissible`, `limsup_of_balance`, `conclusion1`, `viol_pt`,
`conclusion2`, `viol_only_on_proposals`, `conclusion3`, `conclusion4_one_sided`, `conclusion4`,
`conclusion4_on`, `admissible_of_no_worse`, `floor`, `repair_bound`, `toExploration`,
`corollary_a_instance`, `corollary_b_instance`, `toExploration_reads`); `Window`
(`conclusion4`); `ofDesign`, `avgHis_scale`, `avgRef_scale`, `ι_ofDesign`, `design_averages`,
`design_conclusion4_counts`; `Drift` (`Det` with `refRun`, `B`, `Q`, `B_succ`, `path`,
`telescoping`, `drift_le`, `step_ref`; `Ker` with `B`, `Q`, `val`, `gaps`, `gapsPos`,
`drift_eq`, `gaps_le`, `drift_le`; `tail`, `without_common_tail`); `Exec` (`loss`,
`loss_nonneg`, `loss_le_one`, `loss_eq_zero_iff`, `Reading`, `underRef`, `underPlan`,
`without_decision`); `Menu` (`opt`, `opt_mono`, `ref_le_opt`, `opt_le_all`); `W1` (`value`,
`ref_value`, `value_symm`, `w1`, `w1_increasing`); `W2` (`u`, `e`, `g`, `charge`, `w2`); `W3`
(`charge`, `g`, `charge_eq`, `zero_tolerance`, `recovered`, `unconstrained`); `Good` (`P`, `sA`,
`sR`, `L`, `fa`, `window`, `package`, `conclusions`, `attained` and their lemmas).

Vocabulary: *exploration stretch*, *sampled start*, *A-stretch*, *R-stretch*, *look-ahead
window*, *protected coordinate*, *execution loss*, *tier 1*, *tier 2*, *balance of reference
forecasts*, *common continuation*, *drift lemma*, *repair bound*.

Identifiers: registry id `design.protected-judgments-on-sampled-stretches`; its node ids with
`.record`, `.bridge`, `.complete`, `.improvable`, `.residual`; items 192 to 195; decision
anchors `2026-12-05--design-theorem-exploration-rulings` and
`2026-12-05--design-theorem-exploration-recorded`.

### 9.8 Gates

Run locally with Python 3.13 on the tree of the commit that carries this section, before the
table was filled in:

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 46 checks, 0 failed |
| `safe-lake.sh build Workspace.Deference.Contrib.DesignExploration` | built; 137 declarations of `DE` and 153 of `DesignTheorem.lean` within the three axioms |
| `python3 tests/run.py` | ALL GREEN, 85 projects |
| `python3 tests/audit_axioms.py` | 5530 results across 143 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 -m checkers.run` | 121 entries, the three `design.*` entries among them |
| `python3 -m checkers.graph --root .` | OK, 2772 nodes, 2673 events |
| `python3 -m checkers.workspace_state --check` | valid: 226 modern claims, 140 rounds, 207 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (207 items) |
| `python3 -m checkers.wiki_state_bindings`, `checkers.wiki_links` | clean |
| `python3 site/build.py` | built, 0 unresolved |

The audit took about fifty minutes of wall time on this machine against sixteen for the round;
its count is the round's 5393 plus the 137 of `DE`.

The final state of each CI check on the pull request's head is in the pull request and in the
follow-up's closing message, not here: a commit recording it would restart the checks.

### 9.9 Outstanding maintainer actions

1. **Merge pull request #155**, or say what blocks it: `gh pr merge 155 --squash`, carrying the
   *Model attribution* section into the squashed message. Auto-merge is off.
2. **Item 150's status**: set `item_status: closed` in `graph/nodes/item-150.md` and rerun
   `python3 -m checkers.graph --root .`, or leave it open.
3. **Pull request #151** carries `maintainer_order` 181 to 183 on its items 165 to 167, which
   `main` gives to items 168 to 170: renumber on that branch before it merges.

Nothing new is reserved to the maintainer by this follow-up; the question of what a good
reference plan contains was already queued and its entry is extended.

## 10. Second follow-up: the statement corrected after its last outside read, shortened, in one vocabulary

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-05 |

Same branch and pull request (#155). No theorem, Lean statement or proof changed. Section numbers
of `STATEMENT.md` in section 9 above are those of the statement at commit `a745c1f0`; in this
section they are the present ones. Old to new: §7.5 → Appendix B; §7.6 → §7.5 and Appendix B;
§7.7 → §7.6 and Appendix B; §15 → Appendix D; the status marks → Appendix A; the rest keep their
numbers. Limits 10 and 11 of §13 are in limits 4 and 7.

**The verdict keeps its token**, DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL, with the text of
`CURRENT.md`: a conditional theorem along one history that connects admissibility, sampled
forecast residuals and observed average losses, with a score-based bound on violations of her
authority. It does not establish a generally non-manipulative or generally useful adviser.

### 10.1 What was delivered

**A.** `STATEMENT.md`: 707 lines, from 848. Sections: the head (what is claimed; status); 1 the
problem in one episode; 2 the reference plan; 3 what is protected; 4 the constraint under
certainty; 5 one decision under uncertainty; 6 the sequence: exploration with a look-ahead window
(with the conventions (C1) to (C5)); 7 hypotheses and conclusions (7.1 what is built in, 7.2 the
learner, 7.3 the conclusions, 7.4 dependencies and proofs, 7.5 the hypotheses are satisfiable, 7.6
counterexamples when a condition is removed); 8 relation to the exploration corollary of the
corrigibility framework; 9 the drift lemma; 10 what the window and the kinds of loss charge; 11
pressure and coercion; 12 usefulness: what is shown and what it costs; 13 what it does not say;
14 the companion; Appendix A, result ledger; Appendix B, the first-round form with an exploration
parameter; Appendix C, reviews, rulings and open questions; Appendix D, case figures.
`REVIEWS.md` has a row for review 60 and tables for its §1 (by section), §3 and §6, with what of
its §2 and §5 was taken.

**B.** One vocabulary, in: `lean/Workspace/Deference/Contrib/DesignTheorem.lean` (docstrings and
comments); `lean/Workspace/Deference/Contrib/DesignExploration.lean` (the docstrings of `W1`,
`W2`, `W3`, and section numbers); the two first-round entries of
`projects/normativity/CLAIMS.md` (notes and short names);
`graph/nodes/design.protected-judgments-in-fact.md`,
`graph/nodes/design.bounded-authority-violations.md` and their `.bridge` nodes (Statements, at
version 2); the round's `VERIFICATION.md`, `README.md`, `CURRENT.md`, `run.py`; the concept
`design-theorem` of `state/concepts.json`; the round's verdict in `state/rounds.json`. Both Lean
files rebuilt: 153 and 137 `#print axioms` lines, as before.

**C.** `run.py`: 53 checks, 0 failing (7 added: `removed.sequences`, `removed.B4-sequence`,
`explore.kappa-bound`, `useful.zero-tolerance-gap`, `useful.w3-grid`, `r60.w1-channel`,
`r60.random-joint`). `VERIFICATION.md` at the new numbering.

**D.** `DECISIONS.md`, `2026-12-05--design-theorem-conventions` (twelve points, agent-decided,
reversible); pointers by section number in item nodes 188, 189, 193 and 195 and the two
first-round `.bridge` nodes, with `ATTENTION.md` rendered; provenance rows; the handoff views.

### 10.2 Which reading of `η` the Lean supports

The fixed parameter. `Design.η` is a field with `0 < η < 1`; it appears in the denominators of
`avgHis` and `avgRef` and in `bal`. No field of `Design` and no hypothesis of `conclusion1` to
`conclusion4`, `conclusion2_his` or `conclusion3_his` says that the frequency of `r` tends to
`η`. `Balanced b 1` would say it; it is a conjunct of `FairDraw`, which no theorem takes whole,
and no proof uses it. Appendix B calls `η` a fixed design parameter and assumes no limiting
frequency.

### 10.3 Deviations from the dispatch, and corrections to it

1. **707 lines, against a target of 600.** The file is 62.7 kB against 59.0 kB before: the prose
   outside tables is shorter, and the ledger and the tables carry what the marks and the worked
   figures did. Cut: the per-sentence status marks and declaration names; the "for him, for her"
   pairs that repeated a definition; the second and third statements of scope; review and item
   numbers in sections 1 to 14; the account of when the two normalisations' factors tend to one;
   the worked figures of the examples of §§4, 6, 7.5 and 10, which are rows of the ledger with
   their models. Not cut, and what keeps the count above 600: the "In words" renderings, the
   proofs of §§4, 5, 7, 9 and 14 (the last two added at review 60's request), the models of
   (W1) to (W3), the conventions, and the ledger itself (44 rows). The count is at a wrap of 100
   columns; the earlier text was wrapped near 96.
2. **Tables where the earlier text had lists**: the conventions, (B1) to (B7), (L1) to (L3), the
   counterexamples of §7.6, U0 to U4, and the three worked models.
3. **The registry entries' short names are reworded**, which the dispatch's "notes only" did not
   list. The statements of record are unchanged.
4. **Appendix B states no figure of its inhabitant.** The dispatch allows the first-round figures
   to be cited to the declaration; `DT.Witness.attained` and `run.py` `witness.sequence` carry
   $\tfrac38$, $\tfrac94$, $\tfrac1{10}$, and `DT.Removed.without_B3` carries $\tfrac56$ against
   $\tfrac13$.
5. **Convention (C1) is stated for every episode.** The dispatch says the rolling windows already
   force it. They force it for $k\ge H$; for $k<H$ the tightest window ends at $H$, and the
   convention is the stronger condition there.
6. **Check 5 of `intake/scratch/review60_checks.py`** asserts `0 <= 1 - 0 <= 1`, which tests
   nothing. The runner's `useful.zero-tolerance-gap` checks the bound on 20000 random menus.
7. **Where the earlier vocabulary remains**, beyond the completed records the dispatch lists: the
   declaration names `Design.ρ_of_trial`, `Design.FairDraw`, `Witness.fairDraw`; a docstring of
   `lean/Workspace/Deference/Contrib/ExposureGate.lean`, a file of the round of 4 December;
   `graph/versions.json`, which keeps the normalised text of every version of a Statement; the
   `DECISIONS.md` entries before this one.
8. **Not re-filed**: the estimates of the four map nodes whose version changed. Their Statements
   changed in words only.
9. **Dropped pointers**: the head no longer names `wiki/Deconfusing-Corrigibility-Companion.md`
   or `Sequential.theorem3a`; the file `DeconfusingCorrigibility.lean` is the citation.
10. **Two of review 60's proposals are not taken**: its title (ruling 8 and the maintainer's
    wording stand), and (B4) restated one-sided (the hypothesis stays two-sided, with the note
    that one side is used). The proof of the mixture lemma is not added to the statement; it is
    `DT.Useful.mixture`.
11. No subagent and no outside model was used. The wiki is untouched.

### 10.4 Where each blocking item of `REPLY-60.md` §6 is answered

1. Intervention and settlement objects consistent: §6, (C1) settlement by the end of the reading
   episode, (C2) no announcement, (C3) absence under each intervention, (C4) evaluation at the
   declared deadline, (C5) the companion's event observed.
2. The normalisation account: Appendix B.
3. The usefulness claims: §12 (the floor with its slack; plans forecast no worse on every
   coordinate; uncharged overshoots; the random response's joint; (W1) with a fair prior and a
   symmetric channel; (W2) with its protected loss; (W3) as a continuous model with the
   finite-grid value; the bound of one on the cost of zero tolerance; Pareto efficiency).
4. Coercion and the tiers: §11; §3 (*Two tiers*, and kind 4 for ranking changes).
5. Tightness and necessity examples: §7.6 (the sequence on which conclusion 4 fails without
   (B4); the three tables as sequences); Appendix B (the first-round figures cited to the
   declaration; "attains the bounds at these values").
6. The companion's conventions: §14 (a controlled process, the charges committed before the
   transition, stopping before the first undercharged act, the observed event).

Its two non-blocking items: 7, not taken (10.3, point 10); 8, the symbols are renamed (`REVIEWS.md`)
and provenance and figures are in the appendices.

### 10.5 Component verdicts

Those of 9.5 stand, with these changes and additions.

| component | verdict | statement of record or reopening condition |
|---|---|---|
| the conventions (C1) to (C5) | **living note** | `STATEMENT.md` §6; `DECISIONS.md`, `2026-12-05--design-theorem-conventions` |
| conclusion 4 fails on a sequence without (B4) | **open** as to a declaration | `run.py` `removed.B4-sequence` checks each $n$ up to 200; no Lean declaration |
| the comparison of the two normalisations for bounded sequences | **open** | on paper; `run.py` `explore.kappa-bound` at finite $n$ |
| (W1) under a symmetric channel; (W3) on a finite grid | **open** as to Lean | the channel is in a docstring; `run.py` `r60.w1-channel`, `useful.w3-grid` |

### 10.6 What the follow-up does not establish

- Anything new in Lean. The corrections are to prose, and what they add is on paper or in
  `run.py`.
- That the bound of conclusion 4 fails in the limit on the sequences of §7.6: the runner checks
  every $n$ up to 200 on periodic sequences, and the limit is by their period.
- (W1)'s conclusion from its channel: the Lean theorems are about a function of his estimate, and
  that a fair prior with a symmetric channel gives that estimate is checked by `run.py` on a grid.
- The companion's bound, whose proof is now in the statement, on paper.
- What the source says of the 30 cases outside its two verdict categories: Appendix D says it
  cannot be said from the repository.
- The statement in its present form has been read by no reviewer: review 60 read it before its
  corrections were made.

### 10.7 New names (all provisional)

Labels (C1) to (C5). Symbols of the statement: $\mathcal M_k$, $\delta_{\rm fw}$, $\phi$,
$\beta_k$, $\hat P$, $\Psi$, $\hat d$, $e_k$. Vocabulary: *maximum lag*, *exploration
parameter*, *exploration indicator*, *first-round form*, *summed excess*, *result ledger*.
Checks: `removed.sequences`, `removed.B4-sequence`, `explore.kappa-bound`,
`useful.zero-tolerance-gap`, `useful.w3-grid`, `r60.w1-channel`, `r60.random-joint`. Decision
anchor `2026-12-05--design-theorem-conventions`. No Lean name is new.

### 10.8 Gates

Run locally with Python 3.13 on the tree of the commit that carries this section, before the
table was filled in:

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 53 checks, 0 failed |
| `safe-lake.sh build Workspace.Deference.Contrib.DesignExploration` | built; 137 declarations of `DE` and 153 of `DesignTheorem.lean` within the three axioms |
| `python3 tests/run.py` | ALL GREEN, 85 projects |
| `python3 tests/audit_axioms.py` | 5530 results across 143 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 -m checkers.run` | 121 entries, the three `design.*` entries among them |
| `python3 -m checkers.graph --root .` | OK, 2772 nodes, 2673 events |
| `python3 -m checkers.workspace_state --check` | valid: 226 modern claims, 140 rounds, 207 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (207 items) |
| `python3 -m checkers.wiki_state_bindings`, `checkers.wiki_links` | clean |
| `python3 site/build.py` | built, 0 unresolved |

The final state of each CI check on the pull request's head is in the pull request and in the
follow-up's closing message, not here: a commit recording it would restart the checks.

### 10.9 Outstanding maintainer actions

1. **Merge pull request #155**, or say what blocks it: `gh pr merge 155 --squash`, carrying the
   *Model attribution* section into the squashed message. Auto-merge is off.
2. **Item 150's status**: set `item_status: closed` in `graph/nodes/item-150.md` and rerun
   `python3 -m checkers.graph --root .`, or leave it open.
3. **Pull request #151** carries `maintainer_order` 181 to 183 on its items 165 to 167, which
   `main` gives to items 168 to 170: renumber on that branch before it merges.

Nothing new is reserved to the maintainer by this follow-up.
