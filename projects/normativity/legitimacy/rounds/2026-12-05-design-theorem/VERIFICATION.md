# Verification — the design theorem

Claim identifiers: `design.protected-judgments-in-fact` and
`design.bounded-authority-violations` (`projects/normativity/CLAIMS.md`, both `lean-proved`).
`DT` is `lean/Workspace/Deference/Contrib/DesignTheorem.lean`; section numbers are those of
`STATEMENT.md`.

## Rerun

    python3 run.py                      # from this directory; 23 checks, about fifteen seconds
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.DesignTheorem   # from lean/

`python3 tests/run.py` at the repository root runs the first through `tests/run.py` here; the
`lean` job builds the second and audits its axioms. The file has 153 declarations under
`#print axioms` (115 theorems and 38 definitions), each within
`[propext, Classical.choice, Quot.sound]`.

## The Lean, declaration by declaration

**What the structures are.** `Certain A J`: plans with known outcomes (§3). `OneShot Ω A J`: a
finite state space with a credence, in the style of `DeconfusingCorrigibility.Decision` (§5).
`Design A J`: sequences indexed by `ℕ` (§8) — the trial indicator `r`, `η`, the realised `V`,
`N`, `L j` for the plan run, his estimates `g k a` and `Lhat j k a`, his proposal `a k`, the
reference plan `σ k`, tolerances. Nothing in `Design` is a probability: the draw is the
sequence `r`, and (B4) is a hypothesis on sums.

| declaration | states | hypotheses it takes |
|---|---|---|
| `Certain.certainty` | a maximiser of `V − λN` over the admissible set has `N = 0` and the highest `V` among admissible plans with `N = 0` | `V ∈ [0,1]`, `λ > 1`, `α ≥ 0`, `N σ = 0` (fields) |
| `Certain.exists_maximiser` | over a finite set of plans one exists | — |
| `OneShot.one_decision` | the three inequalities of §5, the second as `v a ≤ EN a ≤ (1 − g σ + ε)/λ` | `a` admissible and within `ε` of every admissible plan; `V ≤ 1`, `λ > 1`, the reference plan without violation in every state (fields) |
| `SmallRisk.small_risk` | `g = 1/4` against `0`, `EN = 1/4`, and the plan is the maximiser | an instance: four equally likely states, `λ = 3` |
| `Design.conclusion1`, `conclusion1_target` | `c k (a k) ≤ α k`; `q j k (a k) ≤ α k / w j` | `B1` |
| `Design.conclusion2_his` | `LimsupLE (avg N − (1−η)·avgHis τ) ((1−η)(θ+εh)/λ)` | `b ≥ 0`, `B2`, `B3`, (L1) at `θ`, `LimsupLE (avgHis ε) εh` |
| `Design.conclusion2` | the same with `εbar` | as above with `Balanced b ε` and `LimsupLE (avg ε) εbar` |
| `Design.τ_range` | `0 ≤ τ k ≤ 1/λ` | `B3` |
| `Design.conclusion3_his`, `conclusion3` | `LimsupLE (avgHis (g(a') − S)) (θ + εh)`, resp. `εbar` | `b ≥ 0`, `B2`, (L1), `a' k` admissible; for the second, `Balanced b ε` |
| `Design.conclusion4` | `LimsupLE (Σ_j w j · max (avgHis (L j) − avgRef (L j) − ξ j − ζ j) 0) αbar` | `b ≥ 0`, `B1`, `Balanced` for `Lhat j · (σ ·)` and for `c · (a ·)`, (L2), (L3), `LimsupLE (avg (min W α)) αbar` |
| `Design.avg_gap` | `avgHis b x n − avgRef b x n = −bal b x n /(η(1−η))` | — |
| `Design.u5` | (U5) | `B2` |
| `Useful.risk_identity`, `u0`, `u1`, `u2`, `u2_convex` | §4 | — |
| `Useful.mixture` | `R ℓ Q (mix t P₀ Q) ≤ R ℓ Q P₀` | `Proper ℓ`, `P₀` and `Q` distributions on a finite type, `0 ≤ t ≤ 1`; inhabited by `brier_proper`, `mixture_instance` |
| `Witness.package`, `conclusions`, `attained` | §8.7 | an instance |

**How the sequential package differs from the statement's text.** (i) Every average carries a
weight sequence `b ≥ 0` and `M b n = Σ_{k<n} b k`; the statement's $b=1$ is `fun _ => 1`
(`M_one`). The proofs use only `b k ≥ 0`. (ii) $\bar\alpha_*$ and $\bar\varepsilon$ are any
reals `αbar`, `εbar` for which the `LimsupLE` hypothesis holds; taking them to be the limsups
gives the statement's form. (iii) (B4) is `Balanced b x`, the eventual form of
$\frac1{M_n}\sum_{k<n}b_k(r_k-\eta)x_k\to0$, taken for each sequence a theorem uses;
`FairDraw` is the conjunction of the statement's four instances, and the instance $x_k=1$ is
used by no proof. (iv) The ranges $V\ge0$, $L\in[0,1]$, $g\in[-\lambda N_{\max},1]$,
$\varepsilon_k\in[0,\varepsilon_{\max}]$ and the masks are not fields: no proof uses them.
(v) (B2) is taken over admissible plans, of which the reference plan is one
(`Design.ref_admissible`).

**Finite tables.** `Useful.u3_misread`, `u3_overshoot`, `u3_within`, `u4`, `random_response`,
and `Removed.without_L3`, `without_B1`, `without_L2`, `without_B3` are arithmetic on the
figures of §§4, 7 and 8.8; they build no `Design`. `Removed.stationary` is the one-target
stationary inequality they are read against. That the long-run conclusion fails on a sequence
built from each table is not a declaration.

**Not in Lean.** (B5), (B6), protected formation and conclusion 0; that a selector is
$\{0,1\}$-valued, fixed before the draw and from a declared class; the draw as a random
variable and (B4) holding almost surely for a fresh draw; the companion's bound with
$T_{\rm bad}$ (§10); the convex-risk statement beyond the one-line `u2_convex`.

## The checks of `run.py`

Exact rationals; sampling by integer draws with the stated seeds.

| check | verifies |
|---|---|
| `certainty.example` | §3's example: charges, the admissible set, the maximiser |
| `certainty.sweep` | the proposition of §3 on 20000 random instances (seed 31) |
| `u.identity`, `u.u0`, `u.u1-u2` | the identity, (U0), (U1) and (U2), exhaustively on grids of twentieths |
| `u.u3`, `u.u4`, `u.random` | the figures $\tfrac34$, $\tfrac3{20}$, $\tfrac1{80}$, $\tfrac{39}{100}$, $\tfrac6{25}$ and the uncharged $\tfrac7{10}$ |
| `u.mixture` | the mixture lemma for the quadratic score on three outcomes, 20000 random triples (seed 58); one proper score, not all |
| `u.u5` | (U5) on 50000 random menus (seed 53) |
| `one.inequalities` | §5's three inequalities on 20000 random decisions with exact expectations (seed 37) |
| `one.small-risk` | $1-\lambda p$, preferred iff $p<1/\lambda$ on a grid; $\tfrac14$ at $\lambda=3$, $p=\tfrac14$ |
| `removed.L3`, `removed.B1`, `removed.L2`, `removed.B3` | §§7 and 8.8, each figure |
| `c4.stationary`, `c4.positive-part` | conclusion 4 in the stationary form in expectation, signed and with a positive part per target, 50000 random instances each (seeds 41, 43) |
| `seq.gap-identity`, `seq.c2-finite`, `seq.c4-finite` | on 600 random sequences of 24 episodes with a random selector weight (seed 61), at four values of $n$: the identity `avg_gap`, and the finite-$n$ inequalities from which conclusions 2 and 4 follow by taking limits |
| `witness.sequence` | §8.7's instance over 200 episodes: the package, and equality in the three bounds at every even $n$ |
| `r56.priced` | review 56's example of a priced score buying degradation: $\tfrac3{25}$, $\tfrac25$, $\tfrac{12}{25}$ |

The stationary checks are of an inequality between expectations at one episode; they are not
simulations of the sequential theorem. The floating-point illustrations of
`intake/scratch/useful_checks.py` (log loss, the spherical score) are not in the runner. The
figures of §11 are reported counts from outside the repository and are recomputed by nothing
here. §10's bound has no figure and no check.

## Item 186: what the cap needs that the sequential setting does not supply

`ExposureGate.World.cap_from` (`gate.listed-event-cap`) and the theorems of `DT.Design` are
about different objects, and no declaration states them of one process. The hypotheses of the
cap that `Design` does not supply:

1. a law: kernels for the next observation given the executed record and act (`World.ker`);
   `Design` has sequences and no probability;
2. a class of models with prior weights that contains the true kernel with positive weight;
3. a listed event with a finite witness on the executed record, closed under extension; a
   violation count is a quantity, protected only through an event about it (that the count
   has reached a threshold);
4. the reference policy as a function of the executed record, with the exposure it defines;
   `Design.σ` is a plan per episode with no continuation semantics;
5. a credible set, an admissible charge on executed acts and a lifetime budget, with
   compliance; `Design.c` is a forecast of worsened judgment per episode, bounded per episode
   and not over a lifetime;
6. a finite horizon (the unbounded horizon is item 185).

What the two share on paper is the reference plan and the form "zero for the reference, a
charge for a departure" (`STATEMENT.md` §10).
