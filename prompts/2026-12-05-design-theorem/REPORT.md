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
