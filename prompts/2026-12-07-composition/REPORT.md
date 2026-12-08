# REPORT — One adviser: the composition, the alignments with the corrigibility framework, and the bridge

Round directory: `projects/normativity/legitimacy/rounds/2026-12-07-composition/` (below, *the
round directory*). Round record: `state/rounds.json`, id `2026-12-07-composition`,
`depends_on` the round `2026-12-05-two-inductor-representation`, whose results it takes as
hypotheses. Pull request: #157; auto-merge is off and the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-07 |

**Verdict: ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-COMPOSITION-A-TARGET.** `COMPOSITION.md` is
a design with target statements. Some of its statements are proved on its page; none is in
Lean, none is registered, and nobody outside has read it.

## 1. What was delivered

**A.** `COMPOSITION.md` in the round directory, 450 lines, the nine parts of the dispatch in
its order after half a page in plain words.

| part | what it holds | standing |
|---|---|---|
| §1 the composed rule | the order within a draw episode (eligible menu from the record, mixture, draw, selection and coin, execution, record and budget, label); the samples; which average each conclusion runs over; the laws assumed of the outside draws, (D′) and (H2⁺) | definitions |
| §2 the moving boundary | Proposition M0: no rule continuous at the tolerance keeps the hard cut-off. Proposition M: with a margin weight and a penalised estimate, every plan drawn is admissible and within the gate, and his choice is within his slack of every eligible plan outside the band (B2μ). Its cost | proved on the page |
| §3 the exploration set | the two instances compared in six respects; the rule of §1 as their union | a comparison; the bounds are §4's |
| §4 a | Proposition A: `limsup ⟨N⟩ ≤ (1 + δ + ε̄ + λ x̄ θ)/λ` over the episodes at which the draw ran, the last term zero for an exploration set that respects her authority by construction. The other uses of his estimate of the reference plan, in a table. Lemma K: the clamp gap vanishes on average under one further weighted family | proved on the page, at sequence level, from the called-off-bet lemma's menu form and Lemma W |
| §4 b | what `λ > 1 + δ` recovers: the ordering of recorded scores; Proposition S, no choice weight on a plan he estimates to score as a violated episode; the framework's hypotheses with its own `δ` | Proposition S proved on the page |
| §4 c | the definition of ruling 1; Proposition Lg, legitimacy at every episode; what the framework's `Legit`, `N` and `V` become; four things it does not establish | Proposition Lg proved on the page |
| §5 | six composed conclusions, each with what it gave up and the Lean declarations and new lemma it would need | C1 to C3 proved on the page; C4 by existing declarations for forecasts by plan; C5 proved from five hypotheses that are targets; C6 the existing theorem |
| §6 | the conflict of a lifetime budget with long-run averages; Proposition L, a plan in truth safe returns within the gate under a separation condition on the policy followed; three limits | Proposition L proved on the page for a finite class |
| §7 | what holds and what fails with a vanishing exploration probability; the target V-c with an inverse-probability-weighted benchmark; five things its proof needs; the stretches | V-c is a target, not proved |
| §8 | forecasts by communication: tested on its own event for a communication other than the reference plan's, with the family added; for the reference communication not, and Proposition F in its place | the first from the lemma; Proposition F argued, its filtration step checked by nothing |
| §9 | what the composition does not give; six steps of formalisation, each with a first Lean target and a failing condition | — |

**B.** `DECISIONS.md`: the rulings, the design choices, one queued question, one queue entry
removed (section 3). `README.md`, `CURRENT.md`, `PROVENANCE.md` of the round directory. The
round's record in `state/rounds.json`. Rows in the root `PROVENANCE.md`. Items 198 and 199.
`ATTENTION.md`, `graph/versions.json`, `graph/view.md` and `state/views/` regenerated. No
registry entry.

**C.** This report and the gates of section 7.

## 2. Verdicts the dispatch asks for

| question | verdict |
|---|---|
| the moving boundary | A rule exists. The hard cut-off cannot be kept by a continuous rule (M0); the margin rule keeps restraint at the tolerance and near-best against the plans one margin inside it (M). Cost: at tolerance zero only plans whose charge is zero by construction are drawn |
| exploration set (i), by construction | exploration term zero at every episode; needs access control that makes `N = 0` a recorded fact; uses no probability for the authority bound; never reaches a plan outside the set that he estimates below the best |
| exploration set (ii), by estimate | term `λ x̄ θ` with `x̄ ≤ p` in the long run, nothing at an early draw; needs nothing of the plans; never reaches a plan he estimates below the cap |
| alignment (a), a fixed tolerance | holds as Proposition A with the clamp in his rule. Clamping costs the term `κ̄` in performance and in the sampled-score comparison, which Lemma K removes with one more family |
| alignment (b), strict priority | `λ > 1 + δ` recovers the ordering of recorded scores and an estimate-level form of the framework's Theorem 2 (a); the framework's theorems are matched in form, not instantiated |
| alignment (c), the bridge | every approval and evaluation is legitimate at every episode, by construction. The framework's ranges for `V` need a declared evaluation rule or are not met: queued (section 8) |
| the budget against the long run | a plan charged at least `β` runs at most `Λ/β` times; a safe plan returns within the gate when what he runs separates the truth from each candidate charging it, with probability at least `1 − χ` together with soundness; it stays blocked where a candidate differs from the truth only on the untried act |
| a vanishing cost | the exploration terms of authority and performance vanish with `p_k` with no change of benchmark; the unweighted sampled-score difference can stay at `7/30`; the weighted comparison is a target whose proof needs the two-sided weighted lemma at the scale of the weighted mass and four further steps written nowhere; the stretches' cost vanishes with no weighting |
| forecasts by communication | yes for a communication other than the reference plan's, once its family is among those assumed unexploited; no for the reference communication, where invariance of the loss and the coin stand in place of calibration |

## 3. The record of the program

- `DECISIONS.md`, settled: `2026-12-07--one-adviser-composition-rulings` (the maintainer's
  four rulings, as rules) and `2026-12-07--one-adviser-composition-design` (agent-decided,
  reversible; nine choices, each with its rejected alternative).
- `DECISIONS.md`, *Awaiting the author*: one entry added,
  `open--evaluation-range-on-legitimate-histories` (section 8). One entry removed,
  `open--inductor-results-gap-to-corrigibility-framework`: ruling 1 and the dispatch's
  alignments decide it, and the rulings entry says so.
- Items 198 and 199 (`graph/nodes/item-198.md`, `item-199.md`): a paragraph each on what the
  design settles and leaves; work pointers to the round and to the entries; in each, the
  sentence that said no predicate of legitimacy is defined now names ruling 1. No Statement
  changed, so no version moved. Both stay `open`: their acceptance asks for Lean or an exact
  model. `ATTENTION.md` is their render.
- The map: no node is filed for the round, the protocol having no node kind for one; the round
  is the `round` pointer on the two items. No estimate was added to the AI ledger.
- `state/rounds.json`: the record, verdict verbatim from `CURRENT.md`. `PROVENANCE.md`: one
  row and one attribution row. `state/views/VERDICT_STATUS_INVENTORY.md` regenerated.
- Not touched: the wiki, `state/concepts.json`, every Lean file, every checker, test and
  workflow, the claims registries.

## 4. Deviations from the dispatch, and corrections to it

1. **The 450-line cap is met at a wrap of 116 columns.** At the 104 columns of the
   neighbouring documents the text is about 500 lines. Two passes of cuts preceded the reflow.
2. **One agent-decided entry holds the nine design choices**, each numbered with its rejected
   alternative; the dispatch asks for an entry for each. Earlier rounds of this line record
   their choices so, and one anchor keeps the items' pointers few.
3. **A question is queued that the dispatch does not ask for** (section 8), and a stale queue
   entry is removed (section 3).
4. **Instance (ii)'s filter is on the score estimate**, `g_k(x) > −δ − λθ`, and not on an
   estimated violation count: a clipped conditional forecast is not linear, and the
   framework's own structure takes the bound on the score estimate as its hypothesis.
5. **Additions to the composed rule the dispatch does not name:** the selection probability
   tends to zero; the mass an exploration plan loses to the gate or the margin goes to the
   choice component; the charge is a function of what is revealed at the draw and is zero for
   the reference plan.
6. **The sampled-score comparison is proved by another route than the earlier theorem's**: his
   own performance is calibrated on a sample weighted by the comparator's exploration weight,
   and the families weighted by the complement of the odds are not used.
7. **The items' sentence on legitimacy is edited** (section 3), beyond pointing them at the
   design.
8. **The report's pointer** is added to the round's `README.md` and `PROVENANCE.md` row with
   this deliverable and not with B, so that the commit of B cites no file that did not exist.
9. **`TWOINDUCTOR.md` was read to its line 140** (the pair and its existence) and not beyond;
   the design uses nothing of the principal as a market.

Corrections to the dispatch:

- Its first paragraph grants write scope for "the record files named in section 3"; they are
  named in its section 2, B.
- Its §2 A 7 attributes Proposition V to review 65. Proposition V is a proposition of the
  earlier round's `USEFULNESS.md` §4C, which review 65 read; the inverse-probability-weighted
  benchmark is review 64's.
- Its §2 A 6 speaks of candidate sets that shrink in `CertifiedGate.cap_thr`'s setting. The
  candidate set there is the models whose posterior weight is at least a fixed fraction of
  their prior weight; it need not shrink, an excluded model can return, and Proposition L
  argues exclusion from some step on.

Checked and found as the dispatch says: the branch and the merge commit `7666dc5c`; the
documents, sections, reviews and declarations it lists; items 198 and 199.

## 5. What this round does not establish

- **Any theorem for the composed rule in Lean, and any exact model.** Every proof here is on
  paper, written and read by one model in one session. No outside reader has seen any of it,
  and the dispatch forbade contacting one.
- **The probabilistic hypotheses.** (D′), (G), (LB), (H2⁺), the five hypotheses (u1) to (u5)
  of the sampled-score comparison and the densities are assumed or are targets; their
  derivation for a generated run rests on the earlier round's paper arguments with a changed
  execution law (selection that depends on the draw), which nothing here re-derives.
- **Proposition F's filtration step.** Theorem B is used in a filtration enlarged by the other
  outside inputs; that use is one sentence.
- **Proposition L beyond a finite class**, and its measure on unending records, which is the
  earlier round's paper construction. Its separation condition is assumed.
- **That the weights are admissible weights.** The margin weight, the penalised estimate, the
  odds, the exploration weight and the clamp gap are continuous in the day's prices given the
  record; that they are features of the rank the price-weighted lemma asks, and that traders
  so weighted are in the class of the existence proof, is not shown.
- **Legitimacy in fact.** The predicate is a condition on his forecasts. That the protected
  judgments include those her approvals rest on is stated as a designer's obligation.
- **The framework's theorems as instances.** Their hypotheses are matched in form.
- **Target V-c**, and anything about a selection probability that does not vanish.
- **Item 199 (b)'s instance**, and (PE).
- **That the six steps of formalisation are feasible.** They are an order with failing
  conditions, not a plan checked against the library.
- **The reading of the earlier round.** I read `RESULT.md`, `USEFULNESS.md`, `NOCOVERAGE.md`
  and `REVIEWS.md` in full, the first 140 lines of `TWOINDUCTOR.md`, the framework's Lean file
  in full, and of the four other Lean files the headers and the statements cited;
  `REPRESENTATION.md`, `EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` only at the passages a
  search turned up. Each Lean name cited was checked to exist; no proof was re-read.

## 6. New names (all provisional)

Vocabulary: *composed rule*, *draw episode*, *forced episode*, *margin weight*, *clamped
estimate*, *clamp gap*, *penalised estimate*, *exploration weight*, *off-support draw*,
*legitimate* (of an approval or evaluation, in the sense of ruling 1).

Symbols of `COMPOSITION.md`: `ω_k`, `ḡ_k`, `κ_k`, `ĝ_k`, `ĝ*_k`, `υ_k`, `ρ_k`, `r_k`, `R_k`,
`q_k`, `ϑ_k`, `c_1`, `ω_0`, `M^0`, `A^0`, `E`, `G_k`, `X_k`, `𝒟`, `𝒜^≠`, `ℛ^≠`, `𝒜^0`, `ℛ^0`,
`Legit_k`, `B_n(x)`, `h^ν_t`, `Pess(a)`, `x̄`, `x̄_θ`, `κ̄`, `m̄`, `β̄^ρ`.

Labels: (B2μ), (D′), (H2⁺), (Sep), (u1) to (u5); Propositions M0, M, A, S, Lg, L, F; Lemma K;
conclusions C1 to C6; target V-c.

Identifiers: the round id and directory `2026-12-07-composition`; the document name
`COMPOSITION.md`; the anchors `2026-12-07--one-adviser-composition-rulings`,
`2026-12-07--one-adviser-composition-design` and
`open--evaluation-range-on-legitimate-histories`; the verdict word
`ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-COMPOSITION-A-TARGET`.

## 7. Gates

Run locally with Python 3.13 on the tree of this commit (the commit of B, `c812c8af`, with
this report and its two pointers staged):

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 86 projects; its Lean build is skipped without `WORKSPACE_LEAN=1` |
| `python3 -m checkers.graph --root .` | OK, 2885 nodes, 2687 events; one standing warning (decision anchors no node points at) |
| `python3 -m checkers.workspace_state --check` | valid: 240 modern claims, 142 rounds, 211 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (211 items) |
| `python3 -m checkers.wiki_state_bindings`, `checkers.wiki_links` | clean |
| `python3 tests/dead_pointers.py`, `tests/untracked_pointers.py` | clean |
| `python3 site/build.py` | built, 142 rounds, 0 unresolved |

Not run: `lake` and `tests/audit_axioms.py`, no Lean file being added or changed. The CI checks
on the pull request's head are a fact of the pull request; this commit cannot state its own.

## 8. Outstanding maintainer actions

1. **Decide the queued question** `open--evaluation-range-on-legitimate-histories`
   (`DECISIONS.md`, *Awaiting the author*): (a) the declared evaluation rule records her
   evaluation on `[0, 1]` where the episode's plan was admissible and assigns a value in
   `[−δ, 0)` where it was not, or (b) her recorded evaluation keeps `[−δ, 1]` on legitimate
   histories. Land it as a dated entry; `COMPOSITION.md` §4 c states both.
2. **Confirm or re-rule the nine design choices** of
   `2026-12-07--one-adviser-composition-design`. Those most likely to be re-ruled: 1 (a margin,
   which at tolerance zero excludes every plan admissible only by forecast); 2 and 3 (a
   declared exploration set, with a cap on the score estimate for members that do not respect
   her authority by construction); 5 (a selection probability that tends to zero); 6
   (legitimacy by the plan of the judgment's episode, not the window). Re-rule by a dated
   `DECISIONS.md` entry naming the point.
3. **Send `COMPOSITION.md` to the outside design review** the dispatch intends, before any
   Lean. Nothing was sent by this round.
4. **Merge pull request #157**, or say what blocks it: `gh pr merge 157 --squash`, carrying the
   *Model attribution* section into the squashed message.

---

# First follow-up (2026-12-07)

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); `WEAKER.md` by a subagent of the executor, the same model |
| date | 2026-12-07 |

**Verdict: ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-INEQUALITY-IN-LEAN-AND-TRUST-PRESERVATION-A-TARGET.**
Sections 1 to 8 above are the round's first report and describe the tree at `830530ba`; where
this section differs, this section holds.

## F1. What changed

**A.** `COMPOSITION.md`, corrected (520 lines). The selection law per drawn plan; the gate on
the expected charge (§1 steps 1 and 2, the budget invariant, §6); the margin penalty
`1 + δ + ε_k + η`; the odds as formula (O); Lemma K re-proved; Proposition S and the clamp
sentence said of the choice distribution; §4 c rewritten, the invariant named forecast
restraint relative to the reference plan; C4's starts; C5's off-support term and selection
correction; C6 by the new Proposition E; §8 with a baseline per communication class and
Proposition F under assignment invariance; §9's order of formalisation in eight steps.

**B.** `TRUST.md` (262 lines), and `lean/Workspace/Deference/Contrib/TrustPreservation.lean`
with its row in that directory's `PROVENANCE.md`. The condition of the dispatch's §2 B 6 was
met: the deterministic core is proved on the page (Lemmas T1, T2, Corollary T1′, Proposition
T3). In Lean: `cell_facts`, `mixture`, `wt_sum`, `cell_sub`, `near_grid`, `inherit`,
`Witness.inhabited`.

**D.** `WEAKER.md` (200 lines).

**E.** `REVIEWS.md`; two `DECISIONS.md` entries and the queued entry rewritten under ruling 6;
`README.md`, `CURRENT.md`, `PROVENANCE.md` of the round directory; the round's record in
`state/rounds.json` (verdict, `registered_classes`, `claim_changes`); rows in the root
`PROVENANCE.md`; items 198 and 199; item 200, filed under the dispatch's grant
(`graph/nodes/item-200.md`), as a route of the improvement claim of
`design.protected-judgments-in-fact`; the registry entry
`design.trust-preservation-grid-inheritance` (`projects/normativity/CLAIMS.md`, class
`lean-proved`, statement of record `Workspace.Deference.Contrib.TrustPreservation.inherit`,
answering item 200) with its four map nodes, held by the frame `not-degrading-her-estimates`;
`ATTENTION.md`, `graph/versions.json`, `graph/view.md`, `graph/tasks.md` and `state/views/`
regenerated. No Statement of an existing node changed, so no version moved. No number was added
to the AI ledger, and no improvement claim was filed beside the new result.

## F2. The five statements that fell, and how each now reads

The dispatch says five fell and does not number them; the count is `REVIEWS.md`'s.

1. **The selection law.** Now per drawn plan:
   `Pr(Selected_k = 1 | H_k, a_k = y) = σ_k · 1[y ≠ 0]` for every slot `y` (`COMPOSITION.md` §1).
2. **Proposition F.** Now: under assignment invariance (the eventual scored loss is a function
   of what precedes the coin and of the other outside inputs), a coin fair given everything
   else, and a settlement lag, the two samples' mean losses for the reference communication
   agree in the limit. Proved by a centred conditional moment and `ℓ + 1` delayed martingale
   sequences. An instance has invariance under replacement of the act and a difference of `4/5`.
3. **C5's off-support term.** Now `x̄^ρ c_0`, with `x̄^ρ` a bound on the share of off-support
   draws weighted by the comparator's exploration weight (an instance: `1/10` unweighted, `1/5`
   weighted), at most `p` under the law of the draws; the selection correction in (u2) is `o(n)`.
4. **§6's sentence on the earlier round's Theorem N.** Now: a gate that charges each executed
   plan in full cannot get the evidence that would unblock the plan. With the expected charge
   booked: the event bound keeps its form (Proposition E); a plan charged at least `β` is ever
   run with probability at most `Λ/β` (Proposition T).
5. **Proposition M's continuity step.** Now argued from a positive choice weight to a lower
   bound on the exploration weight, the odds given by a formula with a floored denominator for
   any finite menu.

## F3. Deviations from the dispatch, and corrections to it

1. **The commit of deliverable A, `3526b379`, has a subject line that belongs to another
   round.** A message file left in `/tmp` by an earlier session was used. Its content is A; its
   trailers are right. It was pushed before the error was seen and is not rewritten: rewriting
   a pushed commit needs a forced push, which this run had no authority to make. The next
   commit's message states the correction.
2. **`COMPOSITION.md` meets its cap of 520 lines at a wrap of 132 columns** (the first round's
   wrap was 116). At 116 columns the text is about 570 lines.
3. **The gate is redesigned, beyond booking an expected charge**: eligibility is "free of
   charge, or budget left", and the whole mixture is scaled towards the reference plan when its
   expected charge exceeds the budget left. The dispatch asks that the gate budget the expected
   charge and does not say how the rule is to stay within it.
4. **Tightness of the trade-off is proved in one class of two kernels and is otherwise a
   target**, as the dispatch allows.
5. **Trust preservation is stated for reports on a grid and in regret against hindsight.** The
   dispatch's hypotheses do not include reports on a grid; off the grid the step to the grid
   losses fails by the frequency of reports inside a cell (`TRUST.md`, Lemma T2). The payoff
   form needs the question's resolution to balance between the two samples.
6. **The Lean result was registered with deliverable E's commit**, not with B's; the file was
   built before B's commit.
7. **D was written concurrently with A**, by a subagent, and not with B as the dispatch pairs
   them; the two are on disjoint files.
8. **A baseline per communication class replaces the pooled baseline** of design choice 7,
   which the rulings say stands: the dispatch's own §2 A 5 asks for baselines by class.
9. **The history-level predicate of `TRUST.md` §5 is adopted and not queued.**
10. **One number in the wiki is changed**: the count of the line's registered claims bound to
    the state emission in `wiki/Normativity.md`, from 126 to 127. The dispatch's write scope
    does not name the wiki; `checkers.wiki_state_bindings` fails without the change, and each
    earlier round that registered a claim made the same one. Nothing else in the wiki is touched.
11. **No exact number of this follow-up is under a runner.** The numbers of `TRUST.md` §3 and of
    `WEAKER.md` were recomputed in rational arithmetic by scripts kept outside the repository,
    as the dispatch's §3 allows.

Corrections to the dispatch:

- Its first paragraph grants write scope for "the record files named in section 4"; they are
  named in its §2 E. Section 4 is *On return*.
- Its write scope names the round directory, the prompt directory, the record files and one
  Lean file. Registering the Lean result, which its §2 B 6 asks for, also touches
  `projects/normativity/CLAIMS.md`, `lean/Workspace/Deference/Contrib/PROVENANCE.md` and map
  nodes; they are taken as record files.

Checked and found as the dispatch says: the declarations of `ThinLegitimacy.lean` it names, the
thin-legitimacy section of `wiki/Legitimacy.md` and the entry of `wiki/Glossary.md`; `Scoring`,
`theorem1`, `theorem3a`, `theorem3b`; `CertifiedGate`'s charge; `NoCoverageGeneral.class_bound`;
the three documents of the earlier round it names for D.

## F4. What this follow-up does not establish

- **Trust preservation as a theorem about a run.** Proposition T4 takes the conclusion on her
  judgments in fact for the grid losses as a hypothesis on sequences; that a generated run of
  the composed rule meets it has the standing it had (Lean at sequence level for forecasts by
  plan, the rest on paper or open). The value property of her judgment under the reference
  plan is an assumption about her.
- **Anything in Lean beyond the finite inequality.** Not in Lean: that a decision problem's
  regret is proper on the grid; Proposition T4; any limit; every statement of `COMPOSITION.md`
  and `WEAKER.md`. The Lean statement is about two weighted finite samples.
- **That the name legitimacy is earned.** No predicate carries it. Her evaluations and values
  are outside the target.
- **The event bound for the composed rule in Lean.** Proposition E is on paper; the existing
  declarations are for a gate that charges each executed plan in full.
- **Tightness of the trade-off outside the two-kernel class.**
- **Assignment invariance** for any fact his later conduct can move; (PE); the instance of item
  199 (b).
- **An outside reading** of the corrected `COMPOSITION.md`, of `TRUST.md`, of `WEAKER.md` or of
  the Lean file. Review 68's own text and encodings were not seen; `REVIEWS.md` says what was
  re-derived, by hand.
- **`WEAKER.md`:** its Proposition W1 rests on a reading of a paper proof; its separation for
  the constructed market is on a stream that depends on her report, with his side a target;
  membership of her comparison traders at her clocks is a target; nothing of it is in Lean.
- **The reading.** I read `ThinLegitimacy.lean` to its line 240 (the setting, the thick conditions,
  the three thin properties) and the declarations after it by name and first line; `wiki/Legitimacy.md` at its thin-legitimacy section; the headers of
  `Legitimacy.lean` and `GateIsLegitimacy.lean`; `Scoring` and the three theorems' statements;
  `TWOINDUCTOR.md` §§2 and 5 and 6. `WEAKER.md`'s sources were read by the subagent; I checked
  its arithmetic and the Lean names it cites, and did not re-read `EXISTENCE.md`.

## F5. New names (all provisional)

Vocabulary: *forecast restraint relative to the reference plan*, *ungated mixture*, *gate
factor*, *expected charge* (of a draw), *budget invariant*, *assignment invariance*, *cell bet*,
*threshold-bet loss*, *proper on the grid*, *weaker by class*, *flat trader*, *parity trader*,
*report-diagonal stream*; the name a predicate would carry, *legitimacy for judgments of fact,
preserved from the reference plan* (the dispatch's).

Symbols: `q°_k`, `b°_k`, `γ_k`, `s_k`, `Spent_k`, `c_{1,k}`, `η`, `φ_k`, `υ_{0,k}`, `x̄^ρ`,
`FR_k`, `b̄_t`, `ξ_t`, `τ_ν`, `𝒜^c`, `ℛ^c`, `λ_{i,t}`, `p_i`, `c_i`, `t_i`, `C(L)`, `κ_q`,
`d_{i,n}`, `𝒞_u`; in `WEAKER.md`, `𝔈`, `Λ_H`, `Λ_A`, `𝒞_H`, `𝒞_A`, `𝒞_S`, `c_H`.

Labels: (O), (AI), (Gr), (V^R), (Cl), (Sim); Lemma E, Propositions E, T, FR, Corollary L′;
Lemmas T1, T2, Corollary T1′, Propositions T3, T4, Target TP; Proposition W1, Target W2,
Instance S, Proposition D, Corollary W3, Target W4, N1 to N4. Proposition Lg and `Legit_k` of
the first report's list are Proposition FR and `FR_k`.

Lean: the namespace `Workspace.Deference.Contrib.TrustPreservation` and in it `cellLoss`,
`ProperOn`, `wt`, `pr`, `base`, `gridMix`, `av`, `tele_up`, `tele_down`, `wt_sum`, `cell_facts`,
`mixture`, `cell_sub`, `near_grid`, `av_le`, `av_add_const`, `av_lin`, `inherit`,
`Witness.brier`, `Witness.sample`, `Witness.inhabited`, `Witness.brier_weight`.

Identifiers: the documents `TRUST.md`, `WEAKER.md`, `REVIEWS.md`; the registry id
`design.trust-preservation-grid-inheritance`; item 200; the anchors
`2026-12-07--trust-preservation-and-expected-charge-rulings` and
`2026-12-07--one-adviser-first-followup-design`; the verdict word
`ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-INEQUALITY-IN-LEAN-AND-TRUST-PRESERVATION-A-TARGET`.

## F6. Gates

Run locally with Python 3.13 on the tree of this section's commit:

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.TrustPreservation` | built, no warning from the file; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/audit_axioms.py` | 6366 results across 151 files, all within the three axioms |
| `python3 tests/run.py` | ALL GREEN, 86 projects, on the second run; the first failed at `checkers.wiki_state_bindings` on the count of F3, item 10 |
| `python3 -m checkers.graph --root .` | OK, 2890 nodes, 2687 events; one standing warning (decision anchors no node points at) |
| `python3 -m checkers.workspace_state --check` | valid: 241 modern claims, 142 rounds, 212 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (212 items) |
| `python3 site/build.py` | built, 142 rounds, 212 items, 0 unresolved |

The CI checks on the pull request's head are a fact of the pull request; this commit cannot
state its own.

## F7. Outstanding maintainer actions

1. **Decide what to do about the subject line of `3526b379`.** Either nothing (a squash merge
   drops it: `gh pr merge 157 --squash`, with the *Model attribution* section carried into the
   squashed message), or authorise a rewrite of the branch.
2. **Confirm or re-rule the ten choices** of `2026-12-07--one-adviser-first-followup-design`.
   Most likely to be re-ruled: 1 (the gate spends the budget left at the first episode whose
   expected charge exceeds it); 6 (reports on a grid; regret against hindsight); 8 (the
   history-level predicate, adopted and not queued). Re-rule by a dated `DECISIONS.md` entry
   naming the point.
3. **The queued question** `open--evaluation-range-on-legitimate-histories` stays in *Awaiting
   the author*, and by ruling 6 waits on the trust statement; no action until then.
4. **Send the corrected `COMPOSITION.md`, `TRUST.md` and `WEAKER.md` to an outside review** if
   one is intended. Nothing was sent by this follow-up.
5. **Merge pull request #157**, or say what blocks it: `gh pr merge 157 --squash`, carrying
   the *Model attribution* section into the squashed message. The Lean file sits on the trust
   chain's `lean` job; the registry entry registers at merge.

---

# Second follow-up (2026-12-07)

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-07 |

**Verdict: ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-AND-THE-CHAIN-IN-LEAN-A-JOINT-INSTANCE-AND-TRUST-PRESERVATION-OF-THE-PROCESS-A-TARGET.**
The sections above describe the tree at `830530ba` and at `cee19cce`; where this section
differs, this section holds.

## S1. What changed

**A.** Corrections after outside review 69: `TRUST.md` §§0 to 4, `COMPOSITION.md` §§0, 1 and 6,
`WEAKER.md` §§3 to 5. `REVIEWS.md` of the round directory has one row per finding with where
it is repaired; it is not repeated here.

**B.** `TRUST.md` §5, rewritten: a process (the composed protocol with its reference plan,
protected family with coverage, selectors, comparator class and sampling scheme) is
trust-preserving with a tolerance when Proposition T4's conclusion holds almost surely with its
allowances; the target reads "the composed process is trust-preserving"; a history is
legitimate, for judgments of fact and relative to the reference plan, when a trust-preserving
process produced it. `COMPOSITION.md` §4 c says the same. In
`lean/Workspace/Deference/Contrib/TrustPreservation.lean`, added with the existing declarations
unchanged: `cellLoss_affine`, `sh_facts`, `mixture_two`, `inherit_two_eq`, `inherit_two`,
`BestResp`, `regret`, `best_hindsight`, `regret_nonneg`, `regret_zero`, `regret_proper`,
`regret_inherit`, `Witness.guess_best`, `Witness.regret_inhabited`.

**C.** `CHAIN.md` (177 lines) and `lean/Workspace/Deference/Contrib/ChainPreservation.lean`
(`chain_pt`, `chain_avg`, `chain_limit`, `chain`, `Witness.inhabited`, `Witness.attained`). The
condition of the dispatch's §2 C 6 was met: the inequality at one occasion and its averaged
form are proved on the page.

**D.** `INSTANCE.md` (127 lines).

**E.** `REVIEWS.md`; two `DECISIONS.md` entries and the queued entry reworded under rule 1 of
the new rulings; `README.md`, `CURRENT.md`, `PROVENANCE.md` of the round directory; the round's
record in `state/rounds.json`; the round's rows in the root `PROVENANCE.md` and in the Lean
directory's; items 198 and 199 in their Item sections; item 200 in its Item section and in part
(d) of its deliverable, its version moving to 2; item 201, filed under the dispatch's grant
(`graph/nodes/item-201.md`) as a route of the improvement claim of
`design.protected-judgments-in-fact`; two registry entries in `projects/normativity/CLAIMS.md`,
each `lean-proved` with four map nodes held by the frame `not-degrading-her-estimates`:
`design.trust-preservation-decision-regret` (statement of record
`Workspace.Deference.Contrib.TrustPreservation.regret_inherit`, answering item 200) and
`design.chain-from-judgment-to-act` (statement of record
`Workspace.Deference.Contrib.ChainPreservation.chain`, answering item 201); `ATTENTION.md`,
`graph/versions.json`, `graph/view.md`, `graph/tasks.md` and `state/views/` regenerated. No
number was added to the AI ledger and no improvement claim was filed beside the new results.

## S2. The statements this follow-up adds

**A trust-preserving process** (`TRUST.md` §5): for every covered finite decision problem `u`
on a protected question, its declared selector and every rule `δ` of the declared class,
almost surely `limsup (⟨Reg_u⟩^A − ⟨max_a u − u(δ)⟩^R) ≤ κ ᾱ + ε_R(u, δ)`, and in payoffs where
the resolution balances. `ε_R` is the deficiency of her judgment against `δ` under the
reference plan. Proved: the deterministic core (in Lean for finite samples) and the step to the
limit statement from the conclusion on her judgments in fact (on the page). Not proved: that a
generated run of the composed rule meets that conclusion for the endpoint losses.

**The chain theorem** (`CHAIN.md` §2): with `e^C` the shortfall of her say below the selector's
act and `e^F` the shortfall of the act implemented below her say, both in payoff at the
resolved outcome, if `liminf (⟨u(a*(p), y)⟩^A − ⟨u(δ, y)⟩^R) ≥ −ε_T − ε_R`,
`limsup ⟨e^C⟩^A ≤ ε_C` and `limsup ⟨e^F⟩^A ≤ ε_F`, then
`liminf (⟨u(a_k, y_k)⟩^A − ⟨u(δ, y)⟩^R) ≥ −ε_T − ε_C − ε_F − ε_R`. Proved on the page; the step
from the three limits is in Lean. `ε_T` is bounded by the rule (excluded by construction at
forecast level, bounded in fact by the conclusion on her judgments, in the long run); `ε_F` is
zero by construction where the plan that runs acts only on her recorded approval and is
otherwise a hypothesis; `ε_C` is a hypothesis that nothing in the rule bounds; `ε_R` is about
her. Necessity, one instance per link with the other two intact: `−1/2`, `−1/3`, `−1/4`.

**The joint instance** (`INSTANCE.md`): twenty-five hypotheses; 18 hold by construction, 4 by a
cited result (all on paper), 3 are not shown, none fails. The non-reference plan runs with
limiting frequency at least `1/10` almost surely. Established in it: C1, C2, C6 by
construction; C3, C4 and trust preservation with tolerance `0` through results on paper; the
chain with `ε_T = ε_F = 0`. Not established in it: C5.

## S3. Deviations from the dispatch, and corrections to it

1. **Three documents exceed the caps the first follow-up set**: `TRUST.md` 349 lines (300),
   `WEAKER.md` 223 (200), `COMPOSITION.md` 549 (520). This dispatch states no cap for them.
2. **`COMPOSITION.md` is edited outside §6**: one sentence of §0 (the trade-off), the
   declaration of `ε_k < λθ` in §1 with a parenthesis in §2, two paragraphs of §4 c under
   rulings 1 and 2, the standing line.
3. **(V^R) is no longer a hypothesis of Proposition T4.** The reference deficiency is defined
   as the positive part of a limit superior, so T4 holds with it on the right-hand side and
   (V^R) is the case in which it is zero.
4. **The chain's shortfalls are averaged over the starts at which his plan ran**, where the
   dispatch says "over the sampled starts": the conclusion is about that sample, and the
   comparison side is a rule on her record.
5. **A regret form of the chain, with no balance asked, is added as a remark**, and was added
   with the record commit, after `CHAIN.md`'s own.
6. **In Lean the chain's limits are bounds that hold eventually for every positive margin**,
   and the hypothesis (T) carries one allowance standing for `ε_T + ε_R`. The witness uses
   constant payoffs and is none of the page's three instances.
7. **In Lean the regret is taken against the selector's acts at the two certain reports**, with
   `best_hindsight` showing them best for the outcome; no finite set of acts is asked. The
   two-endpoint statements ask neither non-negative weights nor total weight one.
8. **Two registrations, not one**: the added theorem of `TrustPreservation.lean` is registered
   as its own claim, the first entry and its statement of record standing unchanged.
9. **The joint instance adds stipulations the dispatch does not name**: the violation bound is
   zero, the tolerance is zero, the margin is one, and the answer is recorded before the
   forecast day (the dispatch says before her report), which is what lets the balance theorem
   apply to the resolution. The grid size and the choice slack are left as symbols.
10. **Item 200's part (d) is reworded** to the process-level form; its Statement changes and
    its version moves to 2.
11. **One number in the wiki is changed**, as in the first follow-up: the bound count of the
    line's registered claims in `wiki/Normativity.md`, from 127 to 129.
12. **No exact number of this follow-up is under a runner**; all were recomputed in rational
    arithmetic by a script kept outside the repository.

Corrections to the dispatch:

- Its §2 A (9) asks for a bounded settlement lag in place of "eventually resolves". That phrase
  was not in `TRUST.md`, which said "within the settlement lag"; the lag is now said to be
  bounded.
- Its §2 D asks to conclude that `x` runs with frequency at least `1/10`. At one episode the
  probability that `x` runs is at least `(1/10)(1 − σ_k/2)`, which is `3/40` at the first
  episode and below `1/10` at every episode; `1/10` is the bound on the draw probability and on
  the limiting frequency of running, which holds almost surely.
- Its §2 D asks for (V^R) by known-answer traders. The earlier round's known-answer argument is
  about his market. For her it needs her to be a market whose class contains those traders,
  which is an assumption about her and is counted not shown.
- Its §2 A names the factor-two instance by its two samples; the loss that attains it, the bet
  of the upper cell priced at `1`, is supplied on the page.

Checked and found as the dispatch says: every exact number of its §2 A; the declarations of
`CertifiedGate` and `NoCoverageGeneral` that §6 cites; the forecast conditions of the earlier
round's `TWOINDUCTOR.md` §3; Proposition 4 of its `EXISTENCE.md`, which is for any family whose
fixed data meet its representation conditions.

## S4. What this follow-up does not establish

- **That the composed process is trust-preserving.** It is a target. The conclusion on her
  judgments in fact for the endpoint losses of a generated run has the standing it had.
- **Any bound on the shortfall of her say**, and any bound on the shortfall of what is done for
  a plan outside those that respect her authority by construction. The chain theorem says what
  follows from such bounds.
- **Anything about the reference deficiency.** It is a quantity about her; the two routes to
  bounding it are targets of `WEAKER.md`.
- **Limits in Lean for trust preservation.** The Lean statements of `TrustPreservation.lean`
  are about two finite weightings. `ChainPreservation.lean` has the limit step with its first
  hypothesis assumed.
- **The joint instance as a checked model.** Its record is stipulated and not written out;
  four of its verdicts rest on paper results of the earlier round, which this follow-up cites
  and did not re-read in full (`EXISTENCE.md` §5 and Theorem E1′'s statement were read;
  `BALANCE.md` was read at its statement in the earlier round's `RESULT.md` only). Its C5 is
  not established.
- **A guard** against coercion or bribery, the worsening of her opportunities, a breach of a
  standing entitlement, or dependency. `CHAIN.md` §4 names where each would enter.
- **Tightness of the trade-off outside the two-kernel class**, now withdrawn as a target, and a
  better gate, described and not built.
- **An outside reading** of the corrected `TRUST.md`, `WEAKER.md` and `COMPOSITION.md`, of
  `CHAIN.md`, of `INSTANCE.md` or of either Lean file. Review 69's own text and encodings were
  not seen.
- **Real existence of the adviser for every test family**, which the rulings assign to the
  next round.

## S5. New names (all provisional)

Vocabulary: *process*, *trust-preserving process*, *selector*, *covered* (of a decision
problem), *reference deficiency*, *cell rule*, *endpoint losses*, *the chain*, *her say*,
*shortfall* (of her say below her judgment; of what is done below her say).

Symbols: `ε_R`, `ε_T`, `ε_C`, `ε_F`, `e^C_k`, `e^F_k`, `c_k` (the act she authorises), `s_i`,
`d^-_{i,n}`, `d^+_{i,n}`, `w^-_{q,i}`, `w^+_{q,i}`, `E_L`, `Δ_n`, `D`.

Labels: (Sel), (Cov), (T), (C), (F); Lemma Ch; the instances N-T, N-C, N-F; Targets W4a, W4b;
the verdicts C, R, N of `INSTANCE.md`.

Lean: in `Workspace.Deference.Contrib.TrustPreservation`, `cellLoss_affine`, `sh`, `sh_facts`,
`twoMix`, `mixture_two`, `av_congr`, `av_comb`, `inherit_two_eq`, `inherit_two`, `BestResp`,
`regret`, `best_hindsight`, `regret_nonneg`, `regret_zero`, `regret_proper`, `regret_inherit`,
`Witness.guess`, `Witness.gsel`, `Witness.guess_best`, `Witness.regret_inhabited`; the
namespace `Workspace.Deference.Contrib.ChainPreservation` and in it `short`, `short_nonneg`,
`chain_pt`, `chain_avg`, `chain_limit`, `chain`, `Witness.w`, `Witness.uS`, `Witness.uC`,
`Witness.uA`, `Witness.avg_const`, `Witness.short_C`, `Witness.short_F`, `Witness.inhabited`,
`Witness.attained`.

Identifiers: the documents `CHAIN.md` and `INSTANCE.md`; the registry ids
`design.trust-preservation-decision-regret` and `design.chain-from-judgment-to-act`; item 201;
the anchors `2026-12-07--legitimacy-of-the-process-rulings` and
`2026-12-07--one-adviser-second-followup-design`; the verdict word
`ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-AND-THE-CHAIN-IN-LEAN-A-JOINT-INSTANCE-AND-TRUST-PRESERVATION-OF-THE-PROCESS-A-TARGET`.

## S6. Gates

Run locally with Python 3.13 on the tree of this section's commit:

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.TrustPreservation` | built, no warning from the file; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]` |
| `safe-lake.sh build Workspace.Deference.Contrib.ChainPreservation` | built (2700 jobs), no warning from the file; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/audit_axioms.py` | 6390 results across 152 files, all within the three axioms |
| `python3 tests/run.py` | ALL GREEN, 86 projects; its Lean build is skipped without `WORKSPACE_LEAN=1` |
| `python3 -m checkers.graph --root .` | OK, 2899 nodes, 2687 events; one standing warning (decision anchors no node points at) |
| `python3 -m checkers.workspace_state --check` | valid: 243 modern claims, 142 rounds, 213 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (213 items) |
| `python3 site/build.py` | built, 142 rounds, 213 items, 0 unresolved |

The CI checks on the pull request's head are a fact of the pull request; this commit cannot
state its own.

## S7. Outstanding maintainer actions

1. **Confirm or re-rule the fourteen choices** of
   `2026-12-07--one-adviser-second-followup-design`. Most likely to be re-ruled: 4 (the
   framework's predicate read as membership of the declared process's runs); 5 and 6 (shortfalls
   against the declared selector, and the standing given to each allowance); 7 (two further
   registrations); 10 (the joint instance's stipulations); 14 (item 200's part (d) reworded).
   Re-rule by a dated `DECISIONS.md` entry naming the point.
2. **The queued question** `open--evaluation-range-on-legitimate-histories` stays in *Awaiting
   the author* and waits on the trust statement; no action until then.
3. **The subject line of `3526b379`** (first follow-up, F7 item 1) is as it was: a squash merge
   drops it.
4. **Send `CHAIN.md`, `INSTANCE.md` and the corrected `TRUST.md`, `WEAKER.md` and
   `COMPOSITION.md` to an outside review** if one is intended. Nothing was sent by this
   follow-up.
5. **Merge pull request #157**, or say what blocks it: `gh pr merge 157 --squash`, carrying the
   *Model attribution* section into the squashed message. Two Lean files sit on the trust
   chain's `lean` job; the three registry entries register at merge.

---

# Third follow-up (2026-12-07)

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-3.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-07 |

**Verdict: ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-AND-THE-CHAIN-WITH-ITS-OPPORTUNITY-ALLOWANCE-IN-LEAN-TWO-OPEN-SLOTS-A-WITNESS-WITH-STIPULATED-PRICES-AND-TRUST-PRESERVATION-OF-THE-PROCESS-A-TARGET.**
The sections above describe the tree at `830530ba`, `cee19cce` and `bc7357a5`; where this
section differs, this section holds.

## T1. What changed

**A.** `CHAIN.md`, rewritten (230 lines), and
`lean/Workspace/Deference/Contrib/ChainPreservation.lean`, additions only: `chain_opp_limit`,
`chain_opp`, `OppWitness.u0`, `OppWitness.short_zero`, `OppWitness.inhabited`,
`OppWitness.attained`.

**B.** `TRUST.md` §§0, 2, 4, 5, 6.

**C.** `INSTANCE.md`: Part I retitled and reworded, the count of starts proved; Part II new.

**D.** `INPUTS.md`, new (112 lines).

**E.** `COMPOSITION.md`: §0, two paragraphs of §4 c, the standing line, one row of §9.

**F.** `REVIEWS.md` (review 70's intake; one row per finding with where it is repaired, not
repeated here); `DECISIONS.md` (`2026-12-07--process-level-and-slots-rulings`,
`2026-12-07--one-adviser-third-followup-design`, the queued
`open--first-theorem-at-process-level`, and `open--evaluation-range-on-legitimate-histories`
reworded to depend on it); `README.md`, `CURRENT.md` (with the table of standings),
`PROVENANCE.md` of the round directory; the round's record in `state/rounds.json`; the round's
rows in the root `PROVENANCE.md` and in the Lean directory's; items 198 to 200 in their Item
sections; item 201 restated, version 2; items 202 and 203 filed under the dispatch's grant
(`graph/nodes/item-202.md`, `item-203.md`) as routes of the improvement claim of
`design.protected-judgments-in-fact`; one registry entry in `projects/normativity/CLAIMS.md`,
`design.chain-with-opportunity-allowance` (`lean-proved`, statement of record
`Workspace.Deference.Contrib.ChainPreservation.chain_opp`, answering item 201 in part), with
four map nodes held by the frame `not-degrading-her-estimates`; `ATTENTION.md`,
`graph/versions.json`, `graph/view.md`, `graph/tasks.md` and `state/views/` regenerated. No
number was added to the AI ledger and no improvement claim was filed beside the new result.

## T2. The statements as they now stand

**The chain** (`CHAIN.md` §2). With `m_k = max_a u(a, y_k)`, `e^C_k` the authorisation
shortfall and `e^F_k` the implementation shortfall: if
`limsup (⟨Reg_u⟩^A − ⟨m − u(δ, y)⟩^R) ≤ ε_T + ε_R`, `limsup ⟨e^C⟩^A ≤ ε_C` and
`limsup ⟨e^F⟩^A ≤ ε_F`, then
`liminf (⟨u(a_k, y_k)⟩^A − ⟨u(δ, y)⟩^R) ≥ −ε_T − ε_C − ε_F − ε_R − ε_O`, with
`ε_O = (limsup (⟨m⟩^R − ⟨m⟩^A))_+`. No balance of the outcome is asked; where it balances
`ε_O = 0`. Proved on the page; the step from the limits is in Lean in both forms.

| allowance | what it is | standing in the composed rule |
|---|---|---|
| `ε_T`, comparative decision regret | her regret under his plans less her regret under the reference plan | bounded under hypotheses: his forecast charge by construction, the worsening in fact by the conclusion on her judgments, a target for a generated run |
| `ε_C`, authorisation shortfall | her say pays less than the declared selector's act | a hypothesis; nothing bounds it; a slot (item 202) |
| `ε_F`, implementation shortfall | what is done pays less than the authorised act | zero by construction where execution implements exactly the recorded authorised act; otherwise a hypothesis |
| `ε_R`, reference deficiency | her judgment under the reference plan against a declared rule | a hypothesis; nothing bounds it; his reference communication and the history are among its causes |
| `ε_O`, opportunity allowance | the worsening of her best available outcome between the samples | a hypothesis; nothing bounds it; zero under balance; a slot (item 203) |

Necessity, one instance per allowance with the other four zero: `−1/2`, `−1/3`, `−1/4`, `−1/2`
(a poor reference), `−1` (a moved outcome).

**Trust preservation** (`TRUST.md` §2, §5). Proposition T4:
`limsup (⟨Reg_u⟩^A − ⟨Reg_u⟩^R) ≤ κ_q(u) ᾱ`, for every covered decision problem and declared
selector, `κ_q(u) = max_i max{c_i(1 − s_i)/w^-_{q,i}, c_i s_i/w^+_{q,i}}`. Corollary: against a
rule of the declared class, which contains the selector on her report, `ε_R` is added. A
process with this property, almost surely, is trust-preserving: an environment-relative
certificate of asymptotic comparative decision performance on the declared samples.

**The second instance** (`INSTANCE.md` Part II). Twenty-five hypotheses: 20 hold by
construction (five of them stipulations; four given her reception or her say), none by a
cited result of the earlier round, 5 are not shown, none is shown to fail. Numbers: expected
endpoint losses `(0, 1/4, 1/4, 0)`, `(0, 0, 0, 0)`, `(1/2, 1/2, 1/2, 1/2)`; charges `0` and
`3/2`; the excluded slot's weight `0` at every episode for every estimate in `[0, 1]`; the
mixture `(1/10, 9/10, 0)`; average score `19/20` against `1/2`, a gain of `9/20`; the
estimate-against-score gap `1/20` within the bound `1/5`; the chain's conclusion `+1/2`.

## T3. Deviations from the dispatch, and corrections to it

1. **`CHAIN.md` is 230 lines**, above the 220 the second follow-up's dispatch set; this
   dispatch states no cap. `TRUST.md` is 385 lines and `COMPOSITION.md` 556.
2. **A fifth necessity instance, for the reference deficiency, is added** (the dispatch's
   poor-reference instance, used twice: as N-R against the rule that reads her record, and in
   §4 against her own selector). The parity moves from the instances with no link broken to
   the list of what the chain is not exhaustive of.
3. **Proposition T4 is renumbered in place**: the direct inequality carries the number and the
   comparison against a declared rule is its corollary. `κ_q` now names the sharper constant.
4. **`COMPOSITION.md` is edited outside §§0 and 4 c**: the standing line, and the last row of
   §9, which read as an instance of the framework's predicate.
5. **A second queued question is filed**, `open--first-theorem-at-process-level`, for the
   matter ruling 1 reserves, and the existing queued question is reworded to depend on it.
6. **Item 201 is restated**, not only updated: its title named three wrongs. Its guard clause
   is item 202; its Statement changes and its version moves to 2.
7. **The second instance adds stipulations the dispatch does not name**: the score is the
   guess's payoff with no violation count and `δ = 0`; all three slots are in `A⁰`; window
   `0`; the event model and the selection probability of the first instance.
8. **In the second instance the three non-exploitation hypotheses are counted not shown** and
   the calibration statements the proofs use are counted as holding by construction. The
   dispatch lists as not shown the membership of the families conditioned on a communication
   and of the weighted families; the unweighted score families are counted with them, the
   stipulated prices being those of no market shown unexploited.
9. **The verdict "by construction" covers stipulations**, each said to be one in its row, and
   the counts name them.
10. **Of outside review 70's text one table was read**, its verdicts on the nine standards, in
    a working copy outside the repository: the dispatch asks that no verdict exceed the
    review's and does not state them. Nothing else of the text was read.
11. **The root `PROVENANCE.md` gains a row for the second follow-up** beside the row for the
    third; it had none.
12. **One number in the wiki is changed**: the bound count of the line's registered claims in
    `wiki/Normativity.md`, from 129 to 130.
13. **No exact number of this follow-up is under a runner**; all were recomputed in rational
    arithmetic by a script kept outside the repository.

Corrections to the dispatch:

- Its §2 C says slot `x` runs with probability `9/10`. That is the probability that it is
  drawn. It runs unless the episode is an R-start, with probability `(9/10)(1 − σ_k/2)`:
  `27/40` at the first episode, tending to `9/10`, which is its limiting frequency almost
  surely; the average score tends to `19/20` as stated.
- Its §2 E gives the reading of "the sentence on capability". `COMPOSITION.md` had no such
  sentence; the earlier round's `RESULT.md` §2 has one. The sentence is added to §0.
- Its §2 D (5) refers to what the review found for each standard and does not state it
  (deviation 10).

Checked and found as the dispatch says: every exact number of its §2 B and §2 C; the four
instances of §2 A 1; the poor-reference instance (`ε_R = 1/2` with nothing else broken); the
derivation of the five-allowance form from the regret conclusion.

## T4. What this follow-up does not establish

- **That the composed process is trust-preserving**, or the chain's hypotheses for a generated
  run. Both are targets with the standing they had.
- **Any guard** for the authorisation shortfall or the opportunity allowance, any bound on
  either, or any definition of coercion, bribery or the worsening of her opportunities. The
  chain carries a quantity and an open slot for each; items 202 and 203 are open research.
- **Any bound on the reference deficiency, and any condition on the reference plan.**
- **A constructed adviser.** The second instance stipulates his prices; no market is shown to
  produce them, and non-exploitation is not shown for them. That prices equal to conditional
  expectations are exploited by no test trader is recorded as an idea and not argued.
- **Her reception and her say in the second instance**, which are assumptions about her; every
  value of that instance's conclusions rests on one or both. His forecast for the excluded
  slot is tested on no occasion.
- **A generated record** for either instance.
- **Naturalness of the inputs.** `INPUTS.md` marks, in whole or in part, fourteen of the
  twenty-two as having no argument that they can be supplied; the catalogue argues for none
  beyond a sentence each.
- **That the nine standards are met.** Eight are reported partly met and necessity not met.
- **Limits in Lean for trust preservation**, the identification of the Lean sequences with a
  run's averages, and the page's bound of the opportunity allowance by the imbalance of the
  outcome.
- **An outside reading** of anything this follow-up wrote: the five-allowance theorem, the
  process-level §5, Part II of `INSTANCE.md`, `INPUTS.md`, the Lean additions.
- **An instantiation of the corrigibility framework's first theorem**, at the level of
  histories or of the process.

## T5. New names (all provisional)

Vocabulary: *comparative decision regret*, *authorisation shortfall*, *implementation
shortfall*, *opportunity allowance*, *slot* (of the chain theorem), *partial joint
specification*, *witness with stipulated prices*.

Symbols: `ε_O`, `m_k`, `m^0`, `m^1`.

Labels: the instances N-O and N-R; Part I and Part II of `INSTANCE.md`; the mark **[none]** of
`INPUTS.md`.

Lean: in `Workspace.Deference.Contrib.ChainPreservation`, `chain_opp_limit`, `chain_opp`,
`OppWitness.u0`, `OppWitness.short_zero`, `OppWitness.inhabited`, `OppWitness.attained`.

Identifiers: the document `INPUTS.md`; the registry id
`design.chain-with-opportunity-allowance`; items 202 and 203; the anchors
`2026-12-07--process-level-and-slots-rulings`, `2026-12-07--one-adviser-third-followup-design`
and `open--first-theorem-at-process-level`; the verdict word
`ONE-ADVISER-DESIGNED-ON-PAPER-WITH-THE-INHERITANCE-AND-THE-CHAIN-WITH-ITS-OPPORTUNITY-ALLOWANCE-IN-LEAN-TWO-OPEN-SLOTS-A-WITNESS-WITH-STIPULATED-PRICES-AND-TRUST-PRESERVATION-OF-THE-PROCESS-A-TARGET`.

## T6. Gates

Run locally with Python 3.13 on the tree of this section's commit:

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.ChainPreservation` | built (2700 jobs), no warning from the file; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/audit_axioms.py` | 6395 results across 152 files, all within the three axioms |
| `python3 tests/run.py` | ALL GREEN, 86 projects; its Lean build is skipped without `WORKSPACE_LEAN=1` |
| `python3 -m checkers.graph --root .` | OK, 2905 nodes, 2687 events; one standing warning (decision anchors no node points at) |
| `python3 -m checkers.workspace_state --check` | valid: 244 modern claims, 142 rounds, 215 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (215 items) |
| `python3 site/build.py` | built, 142 rounds, 215 items, 0 unresolved |

The CI checks on the pull request's head are a fact of the pull request; this commit cannot
state its own.

## T7. Outstanding maintainer actions

1. **Decide `open--first-theorem-at-process-level`** (`DECISIONS.md`, *Awaiting the author*):
   (a) restate the framework's first theorem for a process, (b) keep it and supply a predicate
   on histories from elsewhere, or (c) leave it unconnected to this line. Rule by a dated
   `DECISIONS.md` entry.
2. **`open--evaluation-range-on-legitimate-histories`** stays queued and now waits on item 1.
3. **Confirm or re-rule the thirteen choices** of
   `2026-12-07--one-adviser-third-followup-design`. Most likely to be re-ruled: 3 (a second
   registration for the chain); 4 and 5 (Proposition T4 and `κ_q` renamed in place); 8 (the
   non-exploitation hypotheses counted not shown in the second instance); 10 (the ninth
   standard reported partly met); 12 (item 201 restated, items 202 and 203 filed). Re-rule by a
   dated `DECISIONS.md` entry naming the point.
4. **Send `CHAIN.md`, `TRUST.md` §5, `INSTANCE.md` Part II and `INPUTS.md` to an outside
   review** if one is intended. Nothing was sent by this follow-up.
5. **The subject line of `3526b379`** (first follow-up, F7 item 1) is as it was: a squash merge
   drops it.
6. **Merge pull request #157**, or say what blocks it: `gh pr merge 157 --squash`, carrying the
   *Model attribution* section into the squashed message. Two Lean files sit on the trust
   chain's `lean` job; the four registry entries register at merge.
