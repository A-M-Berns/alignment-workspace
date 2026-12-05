# Verification — the design theorem

Claim identifiers: `design.protected-judgments-on-sampled-stretches`,
`design.protected-judgments-in-fact` and `design.bounded-authority-violations`
(`projects/normativity/CLAIMS.md`, all `lean-proved`). `DT` is
`lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `DE` is
`lean/Workspace/Deference/Contrib/DesignExploration.lean`; section numbers are those of
`STATEMENT.md`.

## Rerun

    python3 run.py                      # from this directory; 53 checks, about fifteen seconds
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.DesignExploration   # from lean/

`python3 tests/run.py` at the repository root runs the first through `tests/run.py` here; the
`lean` job builds both files and audits their axioms. `DT` has 153 declarations under
`#print axioms` (115 theorems and 38 definitions) and `DE` has 137 (94 theorems and 43
definitions), each within `[propext, Classical.choice, Quot.sound]`.

## `DE`, declaration by declaration

**What the structures are.** `Explore A I` (§§6, 7): sequences indexed by `ℕ` — Boolean
indicators `P` (his proposal is executed), `sA`, `sR` (sampled starts of the two kinds), with
`sA k → P k` and `sR k → ¬ P k`; the realised `V ≤ 1`, `N` and, for each coordinate `i` of a
finite type `I`, the recorded loss `ℓ i k` of the stretch starting at `k`; his estimates `g k x`
and forecasts `fhat i k x ∈ [0,1]`; his proposal `a k`; the reference plan `σ k`; tolerances.
`Window A J H` extends `Explore A (J × Fin (H+1))` with `L j k`, the loss of type `j` read in
episode `k`, and `ℓ (j, s) k = L j (k + s)`. Nothing is a probability: the sampled starts are
indicators, and (B4) is a hypothesis on averages. `savg s x n` is `Σ_{k<n, s k} x k` over the
number of `k < n` with `s k`, and `0` when that number is `0` (`savg_of_cnt_eq_zero`;
`cnt_eq_card`).

| declaration | states | hypotheses it takes |
|---|---|---|
| `Explore.conclusion1` | `c k (a k) ≤ α k` | `B1` |
| `Explore.conclusion2` | `LimsupLE (savg P N − savg P τ) ((θ + εh)/λ)` | `B2`; (L1) at `θ`, `LimsupLE (savg P ε) εh`; `V ≤ 1`, `λ > 1` (fields) |
| `Explore.viol_only_on_proposals` | `Σ_{k<n} N k = Σ_{k<n, P k} N k` | `B3` |
| `Explore.conclusion3` | `LimsupLE (savg P (g(a') − S)) (θ + εh)` | `B2`, (L1), `a' k` admissible |
| `Explore.conclusion4` | `LimsupLE (Σ_i w i · max (savg sA (ℓ i) − savg sR (ℓ i) − ξ i − ζ i) 0) αbar` | `B1A` ((B1) at sampled A-starts), `Balance i` for every `i`, (L2), (L3), `LimsupLE (savg sA (min W α)) αbar` |
| `Explore.conclusion4_one_sided` | the same | (B4) as `LimsupLE (savg sA (fhat i · σ) − savg sR (fhat i · σ)) 0` |
| `Explore.conclusion4_on` | the same bound for the sum over any `T : Finset I` | as `conclusion4` |
| `Window.conclusion4` | the sum over `j` and `s : Fin (H+1)` with `L j (k + s)` | as `conclusion4`, (L2) and (L3) stated with `L j (k + s)` |
| `ofDesign`, `design_averages`, `avgHis_scale`, `avgRef_scale` | a `DT.Design` as an `Explore`; `avgHis b x n = avgHis b 1 n · avg (b (1 − ρ)) x n` and the same for `avgRef` | `b ≥ 0` |
| `design_conclusion4_counts` | conclusion 4 by counts for a `DT.Design` | `D.B1` and the count-normalised hypotheses |
| `Explore.toExploration` | a `DeconfusingCorrigibility.Exploration` | `B2`, `B3`, `ε k = 0` for all `k`, `g k x ≤ 1` on admissible `x` |
| `Explore.corollary_a_instance`, `corollary_b_instance`, `toExploration_reads` | the framework's corollaries on that instance, and how its `R`, `T`, `ε`, `θ` read | the instance's `UnbiasedFromFeedback` |
| `Drift.Det.telescoping`, `drift_le`, `step_ref` | §9's identity and bound along one path of a deterministic system | — |
| `Drift.Ker.drift_eq`, `gaps_le`, `drift_le` | the same with expectations by recursion over a finite history type | transition weights `≥ 0` (a field); they need not sum to one |
| `Exec.loss`, `loss_nonneg`, `loss_le_one`, `loss_eq_zero_iff` | execution loss and its range | a finite nonempty response type; for the upper bound, a ranking into `[0,1]` |
| `Explore.admissible_of_no_worse`, `floor`, `repair_bound` | §12 | for the last two, `B2` at an episode in which his proposal is executed |
| `Menu.opt_mono`, `ref_le_opt`, `opt_le_all` | the best estimate among plans of charge within `α` is non-decreasing in `α`, at least the reference plan's, at most the unconstrained | a finite plan type; a reference plan of charge `0` |
| `W1.w1`, `W1.w1_increasing`, `W1.ref_value`, `W1.value_symm` | (W1), as statements about `value q p = 1 − risk q p` at his estimate `π` | `π` in `(1/2, 1]`. The model (a fair prior, a symmetric channel of accuracy `π`, she adopts his report, her evaluation is `1` less her squared error) is in the docstring and in no declaration |
| `W3.zero_tolerance`, `W3.recovered`, `W3.unconstrained`, `W3.charge_eq` | (W3), for real allocations | `0 ≤ α ≤ 1/2`; the model's linear forecasts. A continuum of plans; the finite-grid value is `run.py` `useful.w3-grid` |
| `Good.package`, `Good.conclusions`, `Good.attained` | §7.5, the well-behaved adviser | an instance |

**How `Explore` differs from the statement's text.** (i) `P`, `sA`, `sR` are arbitrary
indicators with the two implications; that stretches have length `H + 1`, do not overlap, and
that the reference plan runs inside them are not fields, and no proof uses them. (ii) `a k` is
defined at every `k`; (B1) is stated for every `k`, and conclusion 4 uses it at sampled
A-starts only (`B1A`). (B2) is taken where his proposal is executed. (iii) $\bar\alpha$,
$\bar\varepsilon$ are any reals for which the `LimsupLE` hypothesis holds. (iv) The ranges
$V\ge-\delta$, $\ell\in[0,1]$, $N\le N_{\max}$, $g\ge-\delta-\lambda N_{\max}$, $\varepsilon_k\ge0$ are
not fields: no proof uses them. (v) That the numbers of sampled starts diverge is not a hypothesis.
(vi) `Window.loss_eq` ties `ℓ` to `L`; nothing ties `fhat` at lag `s` to a forecast "of
`L j (k + s)`" beyond (L2) and (L3). (vii) The tiers and the conventions (C1) to (C5) are not in Lean;
`conclusion4_on` is for any set of coordinates.

**The instance of `Exploration`.** `toExploration` needs exact maximisation and `g ≤ 1`; it
sets the framework's `δ` (the statement's $\delta_{\rm fw}$) to `(λ − 1)/2`, with cap `0`. The corollaries are stated in the instance's own terms and
are the framework's theorems applied. No declaration derives `Explore.conclusion2` or
`conclusion3` from them.

**Finite tables.** `Drift.without_common_tail`, `Exec.without_decision` and `W2.w2` are
arithmetic on small instances (`without_common_tail` on a `Drift.Det`).

## `DT`, declaration by declaration

`Certain A J` (§4), `OneShot Ω A J` (§5), `Design A J` (Appendix B): the first-round form, with
an exploration indicator `r` (the episodes run on the reference plan) and an exploration
parameter `η`. `η` is a fixed number in the denominators of `avgHis` and `avgRef`: no field of
`Design` and no hypothesis of its theorems says that the frequency of `r` tends to it
(`Balanced b 1` would, and no proof takes it).

| declaration | states | hypotheses it takes |
|---|---|---|
| `Certain.certainty`, `exists_maximiser` | §4 | `V ∈ [0,1]`, `λ > 1`, `α ≥ 0`, `N σ = 0` (fields) |
| `OneShot.one_decision`, `SmallRisk.small_risk` | §5 | as stated there |
| `Design.conclusion1`, `conclusion1_target` | `c k (a k) ≤ α k`; `q j k (a k) ≤ α k / w j` | `B1` |
| `Design.conclusion2_his`, `conclusion2` | `LimsupLE (avg N − (1−η)·avgHis τ) ((1−η)(θ+εh)/λ)`, resp. `εbar` | `b ≥ 0`, `B2`, `B3`, (L1); for the second `Balanced b ε` |
| `Design.conclusion3_his`, `conclusion3` | `LimsupLE (avgHis (g(a') − S)) (θ + εh)`, resp. `εbar` | `b ≥ 0`, `B2`, (L1), `a' k` admissible |
| `Design.conclusion4` | `LimsupLE (Σ_j w j · max (avgHis (L j) − avgRef (L j) − ξ j − ζ j) 0) αbar` | `b ≥ 0`, `B1`, `Balanced` for `Lhat j · (σ ·)` and `c · (a ·)`, (L2), (L3), `LimsupLE (avg (min W α)) αbar` |
| `Design.avg_gap`, `Design.u5` | `avgHis − avgRef = −bal/(η(1−η))`; the floor | —; `B2` |
| `Useful.risk_identity`, `u0`, `u1`, `u2`, `u2_convex`, `mixture` | §12 | for `mixture`: `Proper ℓ`, distributions on a finite type, `0 ≤ t ≤ 1` |
| `Witness.package`, `conclusions`, `attained` | Appendix B, the inhabitant | an instance |

Every average of `Design` carries a weight sequence `b ≥ 0`. `Useful.u3_misread`,
`u3_overshoot`, `u3_within`, `u4`, `random_response` and `Removed.without_L3`, `without_B1`,
`without_L2`, `without_B3` are finite tables on the figures of §§6, 7.6, 12 and Appendix B;
`Removed.stationary` is the inequality they are read against.

**Not in Lean.** (B5), (B6), (B7), conclusion 0, the conventions (C1) to (C5) and the tiers; any
sampling scheme, and that one gives (B4); the remark of §7.2 on unsettled starts; the bound
for one coordinate after conclusion 4; the drift lemma for general conditional expectations;
the comparison of Appendix B for bounded sequences, and any statement that the two forms of
conclusion 4 agree in a limit; a limsup bound failing on a sequence when a condition is removed
(`run.py` has the sequences of §7.6 at each $n$ up to 200); (W1)'s channel and (W3) on a finite
grid; the bound of $1$ on the cost of zero tolerance; the companion's bound with $T_{\rm bad}$
(§14).

## The checks of `run.py`

Exact rationals; sampling by integer draws with the stated seeds.

| check | verifies |
|---|---|
| `certainty.example`, `certainty.sweep` | §4: the example; the proposition on 20000 random instances (seed 31) |
| `u.identity`, `u.u0`, `u.u1-u2`, `u.u3`, `u.u4`, `u.random`, `u.mixture`, `u.u5` | §12: the identity, (U0) to (U2) on grids of twentieths; the figures $\tfrac34$, $\tfrac3{20}$, $\tfrac1{80}$, $\tfrac{39}{100}$, $\tfrac6{25}$; the mixture lemma for one proper score, 20000 triples (seed 58); the floor on 50000 menus (seed 53) |
| `one.inequalities`, `one.small-risk` | §5 |
| `removed.L3`, `removed.B1`, `removed.L2`, `removed.B3` | §§6, 7.6 and Appendix B, each figure |
| `removed.sequences`, `removed.B4-sequence` | §7.6: the three tables as sequences of 200 episodes with A-starts at even episodes and R-starts at odd ones, and the sequence on which conclusion 4 fails without (B4); at every $n\ge2$ the charge, the residuals of (L2) and (L3), the difference of the reference forecast's two averages and $D_n$ |
| `c4.stationary`, `c4.positive-part` | conclusion 4 in the stationary form in expectation, 50000 instances each (seeds 41, 43) |
| `c4.offset` | §7.3: an average difference of $0$ with a per-occasion worsening of $\tfrac15$ |
| `seq.gap-identity`, `seq.c2-finite`, `seq.c4-finite` | Appendix B: on 600 random sequences of 24 episodes with a random weight (seed 61), the identity `avg_gap` and the finite-$n$ inequalities of the first-round form |
| `witness.sequence` | Appendix B, the inhabitant over 200 episodes: its hypotheses, and the three bounds $\tfrac38$, $\tfrac94$, $\tfrac1{10}$ attained at every even $n$ |
| `explore.c4-finite`, `explore.c2-finite` | §7.3: on 500 random schedules of 30 episodes with a window of 0, 1 or 2 (seed 59), the finite-$n$ inequalities from which conclusions 4 and 2 follow by taking limits, by counts, with the zero-count convention |
| `explore.scale` | Appendix B: the factors $\kappa^{\mathcal A}_n$, $\kappa^{\mathcal R}_n$ at $b=1$ on the same schedules |
| `explore.kappa-bound` | Appendix B: with a random weight $b$ on 600 sequences (seed 83), the weighted masses, the factors, and the comparison $\lvert\langle x\rangle^{\rm his}_n-\langle x\rangle^{\mathcal A,b}_n\rvert\le\lVert x\rVert_\infty\lvert\kappa^{\mathcal A}_n-1\rvert$ and its reference-side form |
| `good.window` | §7.5, the well-behaved adviser over 200 episodes: the package and equality in conclusion 4 from $n=4$ |
| `b4.block` | §7.1: the block example to $n=4^6$; the sampled average is the $1/k$-weighted average, an expectation, and no sampling is simulated |
| `drift.telescoping`, `drift.expectation`, `drift.no-common-tail` | §9: the identity on 5000 deterministic systems (seed 7) and 300 finite processes (seed 71); $\tfrac{16}{25}$ against $\tfrac1{25}$ |
| `exec.without-decision` | §3: $0$ and $\tfrac35$ |
| `carry.trust-used`, `carry.planted`, `carry.wearing-down`, `carry.skill`, `carry.lag`, `carry.own-continuation`, `carry.preparation` | §§6 and 10: $\tfrac{17}{320}$, $\tfrac{57}{320}$; $\tfrac{49}{100}$; $\tfrac7{20}$; $0$; $0$ against $\tfrac75$; $\tfrac7{20}$ against $\tfrac74$; $\tfrac14$ to $\tfrac{81}{100}$ |
| `coercion.placeholder` | §11: the two ways the placeholder misclassifies |
| `useful.opt-mono`, `useful.repair` | §12: on 20000 random menus (seed 67) |
| `useful.w1`, `useful.w2`, `useful.w3` | §12: the three worked models on grids |
| `useful.w3-grid` | §12, (W3) on 4000 random finite grids containing $\tfrac12$ (seed 97): the value $\tfrac12+\tfrac12\max\{x\in X:\lvert x-\tfrac12\rvert\le\alpha\}$, equal to $\tfrac34+\tfrac\alpha2$ exactly when $\tfrac12+\alpha\in X$ |
| `useful.zero-tolerance-gap` | §12, *Costs*: on the menus of `useful.opt-mono`, the best plan at most $1$ above the best admissible one and $1+\varepsilon$ above the proposal; a plan estimated $1$ excluded by a worsening of $10^{-1},\dots,10^{-6}$ |
| `r60.w1-channel`, `r60.random-joint` | §12: a fair prior with a symmetric channel gives his estimate $\pi$ and the value $1-\pi(1-\pi)$, and review 60's signal right with probability $\tfrac34$ gives $\tfrac56$; the random response has loss $\tfrac12$, $0$ or $1$ according to its joint with the fact, and charge $\tfrac6{25}$ when independent |
| `r56.priced` | review 56's example: $\tfrac3{25}$, $\tfrac25$, $\tfrac{12}{25}$ |

The stationary checks are of an inequality between expectations at one episode; the `explore.*`
and `seq.*` checks are of finite-$n$ inequalities on fixed sequences. None simulates a limit.
The `carry.*` checks are the small models of `intake/scratch/carryover_checks.py`: each shows a
charge in a model in which the effect falls on a protected coordinate within the window. The
floating-point illustrations of `intake/scratch/useful_checks.py` are not in the runner. The
figures of Appendix D are reported counts from outside the repository and are recomputed by nothing
here. §14's bound has no figure and no check.

## Item 186: what the cap needs that the sequential setting does not supply

`ExposureGate.World.cap_from` (`gate.listed-event-cap`) and the theorems of `DE.Explore` and
`DT.Design` are about different objects, and no declaration states them of one process. The
hypotheses of the cap that the sequential structures do not supply:

1. a law: kernels for the next observation given the executed record and act (`World.ker`);
   `Explore` and `Design` have sequences and no probability (`Drift.Ker` has transition weights
   and is tied to neither);
2. a class of models with prior weights that contains the true kernel with positive weight;
3. a listed event with a finite witness on the executed record, closed under extension; a
   violation count is a quantity, protected only through an event about it;
4. the reference policy as a function of the executed record, with the exposure it defines;
   `Explore.σ` is a plan per episode with no continuation semantics;
5. a credible set, an admissible charge on executed acts and a lifetime budget, with
   compliance; `Explore.c` is a forecast of worsened judgment per proposal, bounded per
   proposal and not over a lifetime;
6. a finite horizon (the unbounded horizon is item 185).

What the two share on paper is the reference plan and the comparison "the reference plan from
here on" (`STATEMENT.md` §14).
