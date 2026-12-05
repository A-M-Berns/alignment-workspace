# From a record to a reward, for one family of controllers

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED — for a controller that acts, with noise, on a reading of the state, in two environments with one reward: requiring a single reward to explain both environments fixes which value of the reading stands for which state, for every pair of discounts and almost every reward and pair of transition kernels, and fails to do so when the two environments coincide, when transitions ignore the action, and when the reward is the logarithm of a fixed table. Beside it: the statistic that recovers the reading from a record, with three limits on it shown by example; the recovery of variables from exact redundant copies, which no measurement noise survives; and a procedure joining these, run in floating point on nine instances. The procedure does not tell an agent from a device that draws its act from a table. Every component is open.

Nothing here is registered; the support of each statement is named beside it.

Rerun: `python3 tests/run.py` from this directory (25 tests, about one second,
standard library, exact rationals throughout). The scripts under `exploration/` use
floating point and `numpy`; no statement below depends on them, and the test runner
does not run them.

All names in this document are **provisional**.

## 1. The family

`n ≥ 2` states, `m ≥ 2` actions. Environments `i = 1, 2`, each a strictly positive
transition kernel `T_i(s' | s, a)` and a discount `γ_i ∈ (0, 1)`. One finite reward
`f(s, a)`. `V_i` is the entropy-regularised value at temperature one and `π_i` the
corresponding policy:

    V_i(s) = log Σ_a exp( f(s,a) + γ_i T_i(s,a)·V_i ),
    π_i(a | s) = exp( f(s,a) + γ_i T_i(s,a)·V_i − V_i(s) ),

where `T_i(s,a)` is the row vector `T_i(· | s, a)`. The controller holds a *reading*
`b` of the state, drawn from a channel `C(b | s)` afresh at each step, and draws its
act from `π_i(· | b)`: it acts on the reading as if the reading were the state. The
state then moves by `T_i(· | s, a)`.

For `v ∈ R^n` put `(L_i v)(s,a) = v(s) − γ_i T_i(s,a)·v`. Then `log π_i = f − L_i V_i`.

## 2. One reward in two environments

Cao, Cohen and Szpruch, "Identifiability in inverse reinforcement learning"
(arXiv:2106.03498), Theorems 1 and 2, read for this round: for a policy `π̄ > 0` and
any `v`, the reward `f = log π̄ + L v` has value `v` and policy `π̄`; and if two
environments with one reward are *value-distinguishing* — the system
`L_1 w_1 = L_2 w_2` forces `w_1` or `w_2` constant — the reward is determined up to an
additive constant. With `d = log π_2 − log π_1 = L_1 V_1 − L_2 V_2`, the reward is
recovered by solving `L_1 w_1 − L_2 w_2 = d`.

## 3. Which value of the reading stands for which state (`src/alignment.py`)

A record gives the rows of `π_1` and `π_2` indexed by the value of the reading, in an
order that is the same in both environments and is not given. For a permutation `ρ`
of the states let `d_ρ(s,a) = d(ρ(s), a)`. `ρ` is *consistent* when
`L_1 w_1 − L_2 w_2 = d_ρ` has a solution. The identity is consistent.

**Theorem 3.** Fix `n, m ≥ 2` and any `(γ_1, γ_2) ∈ (0, 1)²`. Let `Ω` be the set of
`(f, T_1, T_2)` as in §1, a connected open subset of a real affine space. For each
`ρ ≠ id`, the set of points of `Ω` at which `ρ` is consistent lies in a proper
real-analytic subset of `Ω`, and so has measure zero; so does the set where
`rank [L_1, −L_2] < 2n − 1`. Hence for almost every `(f, T_1, T_2)` the identity is the
only consistent permutation, and the record of the two policies and kernels
determines the correspondence and the reward up to a constant.

*Proof.*
*Analyticity.* `V_i` is the fixed point of a `γ_i`-contraction. The map
`(V, θ) ↦ V − log Σ_a exp(f + γ T V)` is real-analytic with derivative `I − γ P^π` in
`V`, `P^π` the stochastic matrix of the policy; this is invertible, so `V_i`, `d`
and `d_ρ` are real-analytic on `Ω`.

*Reduction.* Fix an action `a_0`; put `P_i = T_i(·, a_0)` and
`Δ_i(s,a) = T_i(s,a) − T_i(s,a_0)`. The equations at `a_0` give
`w_2 = (I − γ_2 P_2)^(-1) [(I − γ_1 P_1) w_1 − d_ρ(·, a_0)]`. Subtracting the equation
at `a_0` from the one at `a`, substituting, and dividing by `γ_1`, with
`κ = γ_2/γ_1`: `ρ` is consistent iff `A w_1 = b_ρ` is solvable, where

    A(s,a)   = −Δ_1(s,a) + κ Δ_2(s,a) (I − γ_2 P_2)^(-1) (I − γ_1 P_1),
    b_ρ(s,a) = [d_ρ(s,a) − d_ρ(s,a_0)]/γ_1 + κ Δ_2(s,a) (I − γ_2 P_2)^(-1) d_ρ(·, a_0).

Since `P_i 1 = 1` and `Δ_i(s,a)·1 = 0`, `A 1 = 0` everywhere, so `rank A ≤ n − 1`. The
same elimination gives `rank [L_1, −L_2] = n + rank A`. When that rank is `2n − 1` the
null space is spanned by `(1/(1−γ_1), 1/(1−γ_2))`, which moves the reward by a
constant.

*Minors.* Let `G` be the sum of the squares of the `(n−1)`-minors of `A` and `H_ρ` the
sum of the squares of the `n`-minors of `[A, b_ρ]`; both are real-analytic on `Ω`.
Where `rank A = n − 1`, consistency is `H_ρ = 0`; elsewhere `G = 0`. So the points at
which `ρ` is consistent lie in `{G H_ρ = 0}`, and the points of deficient rank in
`{G = 0}`. It suffices to exhibit one point with `rank A = n − 1` and `b_ρ ∉ range A`:
there `G H_ρ ≠ 0`, and a real-analytic function on a connected open set that is not
identically zero has a zero set of measure zero.

*A point.* Take a strictly positive probability vector `p`, a vector `v`, and
`ε = 1/(2n)`; `T_1(s, a_0)` uniform, `T_1(s, a_1) = uniform + ε (p − e_s)`, the other
actions as `a_0`; `T_2` any strictly positive kernel not depending on the action;
`f(s,a) = v_s − γ_1 T_1(s,a)·v − log m`. Then `V_1 = v` exactly, `π_1` is uniform,
`Δ_2 = 0`, and `d(s,a) − d(s,a_0) = −γ_1 Δ_1(s,a)·v`. So `A` and `b_ρ` vanish except on
the rows of `a_1`, where

    A = ε (I − 1 pᵀ),        b_ρ(s) = ε (v_ρ(s) − p·v).

`A` has rank `n − 1` with left null vector `p`, so

    ρ is consistent   iff   Σ_s p_s (v_ρ(s) − v_s) = 0.

With `v = p` and the entries of `p` distinct the left side is
`−½ Σ_s (p_s − p_ρ(s))² < 0` for every `ρ ≠ id`. ∎

A solution of the system for `ρ` is a reward in the sense of §1: with
`f̃(s,a) = log π_1(a | ρ(s)) + (L_1 w_1)(s,a)`, the rows of the permuted policy sum to
one, so `w_i` is the value of `f̃` in environment `i` and the permuted policy is its
policy there.

Checked exactly (`tests/test_alignment.py`), with `p = (1, …, n)/(n(n+1)/2)`: the
kernel is strictly positive and stochastic; `A` has zero row sums, rank `n − 1`, the
stated form, and `p` in its left null space; `p · b_ρ = ε Σ_s p_s (v_ρ(s) − v_s)` for
every `ρ`; with `v = p` that sum is `−½ Σ_s (p_s − p_ρ(s))²` for `n ≤ 6`; and, by
comparing the ranks of `A` and `[A, b_ρ]`, only the identity is consistent.
`V_1 = v` and the passage from the full system to `A w_1 = b_ρ` are on paper;
`exploration/alignment_numerics.py` solves the full system in floating point at
this point for seven pairs of discounts, equal pairs included.

**3.1 Where a wrong permutation is consistent.** Every permutation is consistent
when: (a) `T_1 = T_2` and `γ_1 = γ_2`, since then `π_1 = π_2` and `d = 0`; (b) neither
kernel depends on the action, since then `π_i(· | s)` is proportional to `exp f(s, ·)` in both
environments and `d = 0`; (c) `f = log q` for a strictly positive stochastic table `q`, since
then `V_i = 0` solves the equations of §1 in every environment, `π_i = q` and `d = 0`.
These do not exhaust the exceptions. At the point of the proof with `p` uniform and
`v` not constant, every permutation is consistent although `d` is not zero and
depends on the action. With `v = p` and exactly two entries of `p` equal, the
consistent permutations are the identity and the transposition of those two states.
In general, with `M = [L_1, −L_2]`, `ρ` is consistent iff `d_ρ ∈ range M`. Checked
exactly: (c) in `LookupTable`; the two examples in `Exceptions`.

**3.2 Margin.** Let `δ_ρ` be the Euclidean distance from `d_ρ` to `range M` and
`δ* = min_{ρ ≠ id} δ_ρ`. If an estimate `d̂` has `‖d̂ − d‖ ≤ e < δ*/2`, the permutation
whose `d̂_ρ` is nearest `range M` is the identity: permuting rows preserves the norm
and distance to a subspace is 1-Lipschitz, so the identity's distance is at most `e`
and every other is at least `δ* − e`. If every action probability is at least `π_min`
and is estimated within `t ≤ π_min/2`, then `‖d̂ − d‖ ≤ 4 t √(nm)/π_min`. At the point
of the proof

    δ_ρ = γ_1 ε √((m−1)/m) |Σ_s p_s (v_ρ(s) − v_s)| / ‖p‖,

so with `v = p` and entries of `p` at least `Δ` apart, `δ* ≥ γ_1 ε Δ² √((m−1)/m)/‖p‖`.
No positive lower bound on `δ*` holds over all of `Ω`: with `v = t p` and `t → 0`
every wrong permutation stays inconsistent and `δ* → 0`. The closed form for `δ_ρ` is
on paper and agrees with the floating-point runs to `1e-15`.

Not shown: a description of the exceptional set in terms of the controller and the
environments; a lower bound on `δ*` in such terms.

## 4. Variables from redundant copies (`src/variables.py`)

Observables are functions of a hidden world. The *common part* of a set of
observables is the finest variable that is a function of each of them separately.

**4.1** Let each observable be `(e_j(L), N_j)`, `e_j` a bijection of the values of a
hidden variable `L` and `N_j` a private variable, such that every combination of
values of the hidden variables and the private variables is possible. Then the
common part of two or more observables carrying the same `L` is `L` up to
relabelling, and observables carrying different hidden variables have a constant
common part. *Proof.* Tuples of values agreeing in one coordinate have the same `L`,
so classes refine the values of `L`; two tuples with the same `L` are linked through a
tuple agreeing with the first in one coordinate and with the second in another. For
different hidden variables any two tuples are linked the same way. ∎

Checked (`tests/test_variables.py`): three hidden variables recovered with their
footprints from seven scrambled carriers; a coarse copy yields a second, coarser
variable on a larger footprint; overlapping carriers yield overlapping variables;
two sensors each able to flip a bit have a constant common part; a variable carried
in one place is not found.

## 5. Two statistics of a record (`src/belief.py`)

A record of one step: the state `S`, variables `U` recorded before the act, the act
`A`. The *decision state* `D` is the class of `U` under "same law of `A`"; the *state
reading* `B` is the class of `D` under "same law of `S`".

**5.1** Assume `A ⊥ S | U`. Then `A ⊥ S | D` and `A ⊥ S | B`; `D` and `B` are unchanged
by adjoining to `U` a variable `W` with `P(A | U, W) = P(A | U)`; and `B` is constant
iff `D ⊥ S`. *Proof.* `P(a | s, D) = Σ_u P(u | s, D) P(a | u) = P(a | D)`. Within a
value of `B` every value of `D` has the same law of `S`, so
`P(s, a | B) = P(s | B) Σ_D P(a | D) P(D | B)`. Adjoining `W` leaves the classes of
"same law of `A`" the preimages of the old ones, with the same laws of `S`. ∎

**5.2** In the family of §1, with `U` containing the reading: if distinct values of
the reading have distinct rows of the policy and distinct laws of the state, `D` and
`B` are both the reading up to relabelling.

Limits, each by an exact example in `tests/test_belief.py`:

- The order matters: with `U = (X, N)` uniform on four values,
  `P(S=1 | U) = .2, .2, .8, .8` and `P(A=1 | U) = .1, .3, .3, .9`, `B` has three values
  and the statistic built in the other order has two.
- `B` can drop a variable the act depends on.
- `B` depends on how often states occur: with state frequencies `.98, .01, .01` and
  a reading that is right nine times in ten, the most probable state given each
  value of the reading is the common state. A rule matching a value of the reading
  to the state it most often accompanies fails there; §3 is the replacement.
- If the reading is not among the recorded variables and a noisy copy of it is,
  `A ⊥ S | D` fails.

## 6. The procedure (`exploration/end_to_end.py`, floating point)

Handed: low-level observables with a site and a time step each, the device at a
site encoding the same way at every step; which of two environments a record came
from; for the last step the form of §1 and the two discounts. Steps: variables by
§4; among the variables of one step, the smallest set that screens the next step
from the rest, and within it the member the previous step is independent of given
the others (taken as the act, the other as the state); the statistics of §5 on the
variables not screened from the state by the act; the correspondence of §3; the
reward of §2. On nine random instances with three states and three actions each
step returned the variable or table it was built to return, and the reward was
recovered to rounding; the same inversion on the policy as a function of the true
state was off by 5% to 32% of the reward's range.

Each of those agreements follows from the construction of the instances: exact
copies supply §4, the factorisation over time supplies the screening relations, a
policy that uses the reading alone supplies §5.2, and generating behaviour with the
planner that is then inverted supplies §2. The run checks that the steps fit
together. It is not evidence about any system outside the family.

## What is not shown

- That anything the procedure returns is a belief, a goal or an agent. A device
  with a noisy register and a circuit drawing its act from a fixed table `q` passes
  every step and is assigned the reward `log q`, by 3.1(c). Exchanging which
  variable is called the controller's and which the environment's leaves every
  conditional independence unchanged.
- The step that sorts state from act. It rests on strict positivity, on the
  transition depending on both the state and the act, on nothing else recorded
  influencing the next state, and on the controller having no memory beyond what is
  recorded; an act that does not affect the state is not found, and a fresh
  disturbance from the environment passes the test for an act. None of this is
  proved here.
- Any version with measurement noise in the carriers, finite samples in any step
  but the last, a controller that plans under its own uncertainty, or a controller
  whose model of the transitions differs from the true one.
- A lower bound on the margin `δ*` of 3.2 in terms of the controller and the
  environments, or any bound for kernels and discounts that are themselves estimated.
- Whether Theorem 3 is in the literature on dynamic discrete choice.
- The proofs are not machine-checked.

## Sources read for this round

- Cao, Cohen and Szpruch, arXiv:2106.03498, §3 through Remark 5.
- Eisenstat, "Condensation: a theory of concepts" (draft of July 2025): the
  introduction, §4 through Theorem 4.9, Theorem 4.15, §5 through Corollary 5.10. Its
  Corollary 4.6, that in a perfect condensation the latent on a set is a function of
  each observable in the set, is the reason for §4's definition; no theorem of the
  paper is used in a proof above.
- Garrabrant, "Introduction to Cartesian Frames" (LessWrong, 2020), §§3–5. Not used
  in any statement above.
