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
