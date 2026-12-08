# REPORT — Her judgment under the reference plan, worth deferring to, from her being a market

Round directory: `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/` (below,
*the round directory*). Runner: `python3 run.py` there. No Lean file. Round record:
`state/rounds.json`, id `2026-12-07-principal-side`, `depends_on`
`2026-12-05-two-inductor-representation`. Pull request: #158; the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Opus 5.5 (Anthropic) |
| date | 2026-12-07 |

**Verdict: REFERENCE-DEFICIENCY-BOUNDED-ON-PAPER-FROM-NON-EXPLOITATION-BY-A-COMPARISON-FAMILY-WITH-MEMBERSHIP-A-TARGET.**

## 1. What was delivered

`REFVALUE.md` (320 lines). **Theorem R** (on paper, sequence level): if her market is not
exploited by the comparison traders of a declared class `𝒞`, then for every covered decision
problem `u` and every `δ ∈ 𝒞`,
`ε_R(u, δ) ≤ (D_0+D_1)/(2G) + ½ H φ_m`, `H ≤ D_0 + D_1` the largest switch size and `φ_m` the
long-run share of sampled occasions on which her price is within the margin `m` of a switch of
the selected act; with a randomised report, `ε_R ≤ H/(4G)` for the mixture selected.

- **Pointwise inequality** (Lemma 1): `u(δ,y) − u(a*(p),y) ≤ h(y − r) + |h||r − p|`,
  `|h| ≤ D_0 + D_1`; it uses only that `a*(p)` is a best response at `p` against `δ`.
- **The continuity obstacle and its repair.** `h_k` jumps where the rounded report crosses a
  switch of the selected act. Repair A interpolates the stake linearly across `m` around each
  switch; cost `½ H φ_m` (a tapered stake costs `H φ_m`). Repair B rounds the report at random,
  unbiasedly, between the two adjacent grid points; the stake is then continuous with no margin,
  and the rounding term halves to `H/(4G)`; its realised form needs a coin independent of the
  answer and a strong law, not written out. A selector softened by her price, the dispatch's
  first suggestion, fails because the one deferring sees only her report.
- **Which lemma**: `TwoInductor.Quest.Hyp.stake_sum_le` (any stake that is a feature of the
  reading day in `[−1,1]`), then `WeightedBet.SubLin.of_eps` and `SubLin.avg`; neither the
  called-off bet lemma nor the weighted lemma, whose label condition does not arise. No new lemma
  at sequence level; the chain is not assembled as one declaration.
- **Membership** (target): Proposition 4's emitter with the comparison stake; it restricts `𝒞`
  to rules computable from her observation in time polynomial in the reading day.
- **The margin term is needed for the average consequence** (instance, `99/400` against a
  rounding term `1/20`); whether a market unexploited by the whole class needs it is open.
- **What he publishes** (Corollary Q): acting on her report does at least as well, up to the two
  terms, as an exact best response to his published price; nothing is assumed of it. P1 averages
  decision regrets over bet thresholds and adds the disagreement term; neither result is derived
  from the other. Where his published prices are accurate in mean square, acting on her report
  comes within the two terms of the value of knowing the answer, as a consequence.
- **Approximate deference** (Proposition 6): `+ limsup ⟨η⟩`, linear.
- **Ties** (Proposition 7): a record-reading tie rule loses against a fixed one at most
  `(D_0+D_1)(⟨|r−p|𝟙{tie}⟩ + φ^T_m)`; zero where her price at ties is the grid point; instance
  `1/10` (and `1/5` for the fixed rule "always bet"), the loss coming from rounding.
- **More than one binary question** (Proposition 8): the inequality and the trader extend, a
  position `g(y)` in each atom, no coherence used; Repair A extends with crude constants
  (`2 max_y D_y` per margin occasion, rounding `Σ_y D_y/G`); Repair B does not yet. Her side does
  not need the one-binary-question restriction.
- **Instances**: (i) `ε_R = 1/2`, the comparison trader gains `1` per even episode and never
  loses; (ii) `ε_R = 1/20` with `φ_m = 0` and the comparison gain `0`; near-attainment `1/5` at
  `r = 7/10`, the rounding term `1/4` being sharp as a supremum; (iii) `ε_R = 0` for every fixed
  act and `1/2` for the parity rule outside `𝒞`.
- **Inputs with no argument of naturalness**: that she is a market (accepted by ruling 2, not
  argued); that `φ_m` is small under a deterministic report.
- **Nine-row assessment**: yes for the behaviour defined, a decomposition, no condition on what
  he might do, defensible non-redundant hypotheses, improvable approximations and honest scope;
  partly for conditions more basic than the conclusion (the comparison family is close kin to the
  conclusion, more basic only through E1′'s uniform coverage); feasibility on paper and
  conditional on membership; composition not done.

`run.py` (25 exact checks, a few seconds) recomputes every instance and tests Lemma 1 and the
pointwise bounds of both repairs on 300 random rational decision problems over a grid of prices.

## 2. Deviations from the dispatch, and corrections to it

1. **Notation.** The dispatch's `r_k` (her price) and `p_k` (her report) are the reverse of
   `TWOINDUCTOR.md`'s letters, where `r_k` is the reading day and `p_k` her price. `REFVALUE.md`
   follows the dispatch, writes the reading day `ρ_k`, and states the clash.
2. **Instance (ii) does not attain the rounding term.** The dispatch calls `1/20` "the rounding
   term attained". With `D_0 + D_1 = 1` and `G = 2` Theorem R's rounding term is `1/4`, and
   `|h||r−p| = 1/10`; `1/20` is the regret `h(r − t)` with `t = 11/20` the bet's threshold. The
   instance shows the term cannot be dropped. An instance near attainment is added (`1/5`), and
   `1/4 − m` for every `m` shows the term sharp as a supremum.
3. **Which existing lemma.** The dispatch names the called-off bet lemma and the weighted lemma;
   the lemma that serves is `TwoInductor.Quest.Hyp.stake_sum_le`, the account layer under P1.
4. **The softened selector.** The dispatch's first suggested repair, a selector softened over a
   margin, needs her price, which the one deferring does not see. The repairs given are an
   interpolated stake with the selector unchanged, and a randomised report.
5. **Approximate deference.** The dispatch expects the conclusion to weaken under randomisation
   near thresholds; unbiased randomised rounding strengthens it (`H/(4G)`).
6. **A round runner** (`run.py`, `tests/run.py`) ships beyond the dispatch's list, so that every
   number in `REFVALUE.md` is recomputed exactly under `tests/run.py`.
7. **Item number 204**, maintainer order 218: pull request #157's branch has filed items 200 to
   203 with orders up to 217.

## 3. The record

`DECISIONS.md`: `2026-12-07--principal-side-rulings` (the maintainer's five rulings, as rules)
and `2026-12-07--principal-side-choices` (nine agent-decided, reversible choices, each with the
rejected alternative). `ATTENTION.md` item 204, through `graph/nodes/item-204.md`, a route of
`design.protected-judgments-in-fact.improvable` beside items 187 to 199, its work pointers the
round and the two anchors. No registry entry. `PROVENANCE.md` (top level and the round
directory); `state/rounds.json`; `graph/tasks.md`, `graph/view.md`, `graph/versions.json`
regenerated; the handoff views regenerated after this report's names list. Nothing is reserved
to the author; *Awaiting the author* is unchanged.

## 4. Component verdicts

Nothing is closed: no Lean declaration or house-checker invocation stands for a result here.
**Living note:** `REFVALUE.md`. **Open** (item 204): membership; the chain for a general stake
as one declaration with a witness; the margin term for a market unexploited by the whole class;
the realised form of the randomised report; the randomised report for more than two answers; an
outside reading.

## 5. What this round does not establish

- That her judgment under the reference plan is worth deferring to: Theorem R is proved from a
  stated consequence of non-exploitation by a comparison family, and that her being a market
  supplies it (membership) is not shown.
- Anything kernel-checked beyond the three existing lemmas the step from non-exploitation uses;
  the assembly and every repair are on paper, and `run.py` tests the pointwise bounds on finite
  grids only (`test-supported` in strength).
- The margin term's necessity for a market, as against for the average consequence.
- The realised form of Repair B; Repair B beyond two answers; Proposition 8's constants are crude.
- Anything about a single occasion, her own expectation of her later judgments, a rule outside
  the class, her say, her evaluations or values, or a principal who is not a market
  (`REFVALUE.md` §10).
- Composition with the adviser's side; that is the companion round's.
- Any outside reading: nobody outside has read `REFVALUE.md`.

## 6. New names (all provisional)

Vocabulary: *reference deficiency* `ε_R`, *selector*, *rule* (of her observation), *covered
decision problem*, *comparison trader*, *comparison stake*, *switch point*, *margin*, *margin
share* `φ_m`, *switch size* `H`, *rounding term*, *margin term*, *interpolated stake*, *tapered
stake*, *randomised report*.

Statements: Lemma 1, Repair A, Repair B, Theorem R, Corollary Q, Propositions 6, 7 and 8.

Identifiers: item 204; the anchors `2026-12-07--principal-side-rulings` and
`2026-12-07--principal-side-choices`; the verdict word
`REFERENCE-DEFICIENCY-BOUNDED-ON-PAPER-FROM-NON-EXPLOITATION-BY-A-COMPARISON-FAMILY-WITH-MEMBERSHIP-A-TARGET`.

## 7. Gates

Run locally with Python 3.13 at `33aa4635` with this report staged:

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 25 checks, 0 failed |
| `python3 tests/run.py` | ALL GREEN, 87 projects (Lean build skipped locally; no Lean file changed) |
| `python3 -m checkers.graph --root .` | OK, 2886 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 240 modern claims, 142 rounds, 212 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (212 items) |
| `python3 site/build.py` | built, 4172 paths, 0 unresolved |

CI on the pull request is reported in the round's final message, from a fresh query after the
last push.

## 8. Outstanding maintainer actions

1. **Merge pull request #158**, or say what blocks it: `gh pr merge 158 --squash`, carrying the
   *Model attribution* section into the squashed message. Auto-merge is off.
2. **If pull request #157 lands first with more items**, check that item 204 and maintainer
   order 218 are still free (`ls graph/nodes/item-204.md` on `main`), and renumber in
   `graph/nodes/item-204.md` and `DECISIONS.md` if not.
3. **The round's nine choices** are agent-decided and reversible
   (`2026-12-07--principal-side-choices`): re-rule in `DECISIONS.md` where one is wrong, in
   particular choice 2 (interpolated stake over a randomised report as the main form).

## Attribution

| | |
|---|---|
| prompt-author model | Claude Fable 5.2 (Anthropic) |
| executor model | Claude Opus 5.5 (Anthropic) |
| dispatched | 2026-12-07 |
| executed | 2026-12-07 |
