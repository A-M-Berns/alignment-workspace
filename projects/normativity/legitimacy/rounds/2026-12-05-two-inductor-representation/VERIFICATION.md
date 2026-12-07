# Verification register: the lemma for a menu and with weights, T1's three inequalities, the one-off bound with and without coverage, usefulness on samples, and the principal as a market

Thirteen registered results, all `lean-proved`. Two are in
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean` (namespace
`Workspace.Deference.Contrib.CalledOffLearner`) and answer item 187 in part; two are in
`lean/Workspace/Deference/Contrib/CertifiedGate.lean` (namespace
`Workspace.Deference.Contrib.CertifiedGate`) and answer items 190 and 196 in part; two are in
`lean/Workspace/Deference/Contrib/InductorUseful.lean` (namespace
`Workspace.Deference.Contrib.InductorUseful`) and answer item 189 in part, with
`USEFULNESS.md` their statement in words; two are in
`lean/Workspace/Deference/Contrib/WeightedBet.lean` (namespace
`Workspace.Deference.Contrib.WeightedBet`) and answer items 103 and 189 in part, with
`USEFULNESS.md` §§4A and 4B; two are in
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean` (namespace
`Workspace.Deference.Contrib.NoCoverageGeneral`) and answer item 196, with `NOCOVERAGE.md`;
three are in `lean/Workspace/Deference/Contrib/TwoInductor.lean` (namespace
`Workspace.Deference.Contrib.TwoInductor`) and answer item 197, with `TWOINDUCTOR.md`: they are
category II, statements about the principal's market, and no hypothesis of theirs enters any of
the other ten.
The lemma in
its smallest form is registered separately and its register is `CURRENT.md`. `RESULT.md` states
the fourteen results together in words, each under the protocol it is proved for and with one
status per individual claim (its §4.6). Names are provisional.

| claim | statement of record |
|---|---|
| `called-off-bet.menu-unbiased-in-unit-interval` | `menu_unbiased` |
| `design.inductor-learner-three-inequalities` | `Learner.T1` |
| `gate.certified-potential-bound` | `cap_thr` |
| `gate.no-coverage-forces-reference` | `NoCoverage.forces_reference` |
| `design.inductor-usefulness-on-samples` | `Explorer.useful` |
| `design.untried-communication-limit` | `Limit.never_tried` |
| `called-off-bet.price-weighted-unbiased` | `weighted_unbiased` |
| `design.inductor-usefulness-one-estimate` | `MixedExplorer.useful` |
| `gate.no-coverage-surgery-bound` | `surg_lower` |
| `gate.partial-coverage-bound` | `cap_family` |
| `design.principal-inductor-no-worse-than-published` | `Quest.Hyp.P1` |
| `design.silence-necessity-quarter` | `Quest.Hyp.T2` |
| `design.publication-gain-quarter` | `Quest.Hyp.P4` |

## How to rerun

- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.CalledOffLearner`. The file ends
  with a `#print axioms` line for each of its 195 declarations; 163 report
  `[propext, Classical.choice, Quot.sound]`, 13 `[propext, Quot.sound]` and 19 no axiom. No
  `sorry`, no `axiom`, no `maxHeartbeats`. `python3 tests/audit_axioms.py` at the repository
  root re-elaborates it.
- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.CertifiedGate`. A `#print axioms`
  line for each of its 94 declarations; 93 report `[propext, Classical.choice, Quot.sound]` and
  one no axiom. No `sorry`, no `axiom`, no `maxHeartbeats`.
- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.InductorUseful`. A `#print axioms`
  line for each of its 97 declarations; 88 report `[propext, Classical.choice, Quot.sound]` and
  9 no axiom. No `sorry`, no `axiom`, no `maxHeartbeats`.
- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.WeightedBet`. A `#print axioms`
  line for each of its 130 declarations; 128 report a subset of
  `[propext, Classical.choice, Quot.sound]` and 2 no axiom. No `sorry`, no `axiom`, no
  `maxHeartbeats`.
- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.NoCoverageGeneral`. A
  `#print axioms` line for each of its 91 declarations; 81 report a subset of
  `[propext, Classical.choice, Quot.sound]` and 10 no axiom. No `sorry`, no `axiom`, no
  `maxHeartbeats`.
- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.TwoInductor`. A `#print axioms`
  line for each of its 88 declarations; 78 report a subset of
  `[propext, Classical.choice, Quot.sound]` and 10 no axiom. No `sorry`, no `axiom`, no
  `maxHeartbeats`.
- Exact arithmetic: `python3 run.py` in this directory (103 checks), or `python3 tests/run.py`.
  The checks named `r66.*` and `r67.*` are for the corrections after outside reviews 66 and 67:
  downward rounding and the mesh bound, the orientation of the one-sided forecast conditions,
  charge control of sampled worsening, the aggregate obstruction, the evaluation bound with the
  known-answer gains and the self-referential question, a stake that gains on the silent sample
  where the displayed conditions hold, and the authority inequality with the tolerance it gives
  under a lower bound on the reference estimate.
  The checks named `r65.*` are for the corrections after outside review 65: the exploration odds
  as one expression for a finite menu, the decomposition behind the bound `(1 − p) εbar + p c0`,
  the random construction in which the label hypothesis fails, the block schedule of a vanishing
  exploration share, the expected undercharging of one risky transition, the precedent bound
  given clean precedents, and the difference between the modified environment's probability and
  the original's.
  The checks named `ti.*` are for the principal as a market: the identity of P1 and the split of
  the position into its two gated stakes on a grid, the witness's prices, losses and averages,
  the two decompositions of her loss on the silent sample, a pseudorandom instance in which the
  silent loss is `1/4` and no gated stake gains, and the chain from calibration and balance to
  the charge.
  The checks named `wb.*` are for the weighted lemma and usefulness with one estimate: the
  inequality that puts the weighted mass in the normaliser, the witness's choice distributions,
  odds, averages and weighted mass, the instance N2 under the mixed rule, the instance without
  the label hypothesis, and the instance with a vanishing exploration share. The checks named
  `nc.*` are for the one-off event with no coverage: the surgery bound and the bound from one
  charge by enumeration on small random worlds, the witnesses' numbers, the precedent
  inequality on a grid and for exchangeable occasions, and the two-sided estimate along a path
  of caps.
  The checks named `use.*` are for the usefulness results: the share bound and the chain of
  Theorem U on random samples, the algebra of Proposition 2, the instance N2, the witness's
  numbers and the limit instance's charge.
  The checks named `cg.*` recompute the numbers of the witness of `CertifiedGate.lean` and
  enumerate the two bounds on small worlds. The checks named `ex.*` are for the proofs on
  paper: the two series `EXISTENCE.md` and `ONEOFF.md` use, by their partial sums, and the node
  counts and price-leaf days of the test traders' strategies on a mirror of the Lean
  definitions, for nine episodes, both sides and lags up to two. They check the numbers, not
  the proofs.

## Objects

**A settlement account** (`Acct`). Forecast days `d k`, strictly increasing, and for each
episode a list `unit k` of unit trades, each a coefficient (an expressible feature of prices up
to day `d k`), a sentence and the truth value the sentence turns out to have. An empty list is
an episode in which the account does not bet. `Acct.trader ε` is a `LogicalInduction.Trader`:
on day `d k` it trades `unit k` scaled by `ε · wealth k`, where `wealth k` is the product over
earlier episodes of `1 + ε ·` (realised unit gain), an expressible feature of earlier prices
with the recorded truth values as rational constants. `Acct.Hyp` asks: a floor `η k ∈ [0, 1]`
with bounded partial sums; a signed error `z k` with `z k² ≤ [r k]`; realised unit gain at
least `z k − 2 η k`; unit gain at least `−3` in every world; **settlement**: when the account
bets at `k'`, every world consistent with stage `d k'` gives the sentences of each earlier
episode their recorded values; a consistent world at every stage; infinitely many bets.

**A family of bets on a quantity in `[0, 1]`** (`TBet`). Forecast days, a mesh `mesh k ≥ 1`, a
condition `ψ k`, thresholds `φ k t`, floors `η k ∈ (0, 1]`, Booleans `r k` and `y k t`, a lag.
With `a k t = P (d k) (φ k t ⋏ ψ k)` and `b k = P (d k) (ψ k)`:
`forecast k = (1 / mesh k) Σ_{t < mesh k} min 1 (a k t / max (b k) (η k))`, the conditional
expectation of `REPRESENTATION.md` §1, and `Ym k = (1 / mesh k) Σ_t [y k t]`. `TBet.units` is
the aggregate threshold portfolio: per threshold the two unit trades of `CalledOffBet.lean`
(the buying side gated), each scaled by `1 / mesh k`. `TBet.acct up j`, `j < lag + 1`, holds
that portfolio at the episodes congruent to `j` modulo `lag + 1`.

`TBet.Hyp P DP`: (1) the floors have bounded partial sums; (2) `b k ≥ 0` and `a k t ≥ 0`; (3)
every world consistent with `DP.D (d (k + lag + 1))` has `ψ k` true iff `r k`, and
`φ k t ⋏ ψ k` true iff `y k t` and `r k`; (4) every stage has a consistent world.
`TBet.Reads Y`: where `r k`, `y k t` iff `t / mesh k < Y k`.

**A learner** (`Learner A J H`). The record sequences of `DesignExploration.Explore`, a market,
a deductive process, and three families of `TBet`, each with its realised set matched to the
sample it is tested on:

| family | realised at `k` iff | reads |
|---|---|---|
| `bS x` | `P k` and `a k = x` | the normalised score `(V k − λ N k + δ + λ N_max) / (1 + δ + λ N_max)` |
| `bA (j, s) x` | `sA k` and `a k = x` | `L j (k + s)` |
| `bR (j, s)` | `sR k` | `L j (k + s)` |

Fields beside these: `V k ∈ [−δ, 1]`, `N k ≤ Nmax`, `L j k ∈ [0, 1]`; `sA_ne`, at a sampled
A-start `a k ≠ ref`; each family meets `TBet.Hyp` and reads its quantity; `1 / mesh k` tends to
zero, uniformly in the slot; no account trader of any family, either side, any account, any
rational `ε ∈ (0, 1/6]`, exploits the market. `Learner.toWindow` is the map to
`DesignExploration.Window`: `g k x = (1 + δ + λ N_max) · (bS x).forecast k − (δ + λ N_max)`;
`fhat i k x` is `(bR i).forecast k` for `x = ref` and `(bA i x).forecast k` otherwise.

## `menu_unbiased`

**Statement.** Slots `c : A` (finite), families `Tm c`, a sample `s` and a choice `a` with
`(Tm c).r k` iff `s k` and `a k = c`. If every `Tm c` meets `Hyp`; `cnt s n → ∞`; no account
trader of any slot, side, account and rational `ε ∈ (0, 1/6]` exploits `P` relative to `DP`;
`Y k ∈ [0, 1]` where `s k`; every `Tm c` reads `Y`; and `1 / (Tm c).mesh k → 0` uniformly in
`c`: then over the sample the average of `Y k − (Tm (a k)).forecast k` has `limsup ≤ 0`, and so
has the average of `(Tm (a k)).forecast k − Y k`.

**What each part of the dispatch's B is, in it.**

| part | declarations | what is proved |
|---|---|---|
| 1, quantities in `[0, 1]` | `TBet.units`, `TBet.lval_units`, `TBet.rval_units`, `avg_gain_ge`, `TBet.Reads.Ym_sub`, `savg_vanish` | one aggregate portfolio per episode; its realised gain is at least the signed error of the aggregate forecast less `2 η k`; `0 ≤ Ym k − Y k ≤ 1 / mesh k`; the average of the mesh error over the sample tends to zero |
| 2, delay and lag | `Acct.Hyp.nw_decomp`, `Acct.Hyp.sum_le`, `spaced`, `TBet.Hyp.acctHyp`, `TBet.Hyp.sum_le` | `lag + 1` accounts, each a sequential settlement account; net worth in a consistent world is settled wealth less one plus the last stake's gain; the accounts' bounds add to `ε Σ_{k<n} z k ≤ C + 4 ε² cnt r n` |
| 3, a menu | `sum_ι_menu`, `menu_sum_le`, `menu_bias_le`, `menu_unbiased` | the slots' bounds add to one for the sample, then divide by its count |

**Added hypotheses, and whether an inductor meets them.** Nonnegative prices: yes, an
inductor's prices are in `[0, 1]`. A consistent world at every stage: a property of the
process. Non-exploitation by the account traders: for a logical inductor it follows once those
traders are efficiently computable, which nothing here proves. The matched realised sets and
the reading of the thresholds are conditions on the record.

## `Learner.T1`

**Statement.** For a learner `X`: if `B1A` (his proposal's charge is at most `α k` at sampled
A-starts), `B2` (where his proposal is executed, every admissible slot is estimated at most
`g k (a k) + ε k`) and `Balance i` for every coordinate hold of `X.toWindow`; `cnt P`, `cnt sA`,
`cnt sR → ∞`; `limsup ⟨ε⟩^P ≤ ε̄` and `limsup ⟨min W α⟩^A ≤ ᾱ`: then

1. `limsup (⟨N⟩^P − ⟨τ⟩^P) ≤ ε̄ / λ`;
2. for every admissible `a'`, `limsup ⟨g(a') − S⟩^P ≤ ε̄`;
3. `limsup Σ_{j,s} w (j, s) · (⟨L j (· + s)⟩^A − ⟨L j (· + s)⟩^R)_+ ≤ ᾱ`.

These are `Explore.conclusion2`, `Explore.conclusion3` and `Window.conclusion4` with learner
allowances `0`, supplied by `Learner.l1`, `l2`, `l3`, each from `menu_unbiased`.

**The sampling repair.** `Learner.l2` uses `sA_ne`. With it the pieces fit: at a sampled A-start
`fhat i k (a k)` is the A-conditioned forecast of the proposed slot, which the lemma calibrates
on exactly those occasions. Without it, an A-start at which he proposes the reference slot has
`fhat i k (a k)` equal to the R-conditioned forecast, calibrated on R-starts only.

**Against the representation's T1.** (i) and (iii) are the settlement, consistency and range
fields. (ii) enters as `sA_runs`, `sR_ref`, `sA_ne` and the matched realised sets. (iv) and (v)
are hypotheses of the theorem. (vi), no effect of the label, is used by no step. That he
chooses by the rule of §1 enters as `B1A` and `B2`. The families are data with a semantic
settlement condition, not derived from a syntax of record atoms, and may have different
forecast days. (B3)'s range clause and the coarse bound on violations are not in the file.

## The witness

`Wit.learner : Learner Bool Unit 0`, with `Wit.b1`, `Wit.b2`, `Wit.balance`, `Wit.divP`,
`Wit.divA`, `Wit.divR`; `Wit.T1` is the conclusion, tolerances `0`.

- Slots `Bool`, reference `false`; he always proposes `true`. Episodes in threes: a sampled
  A-start, a sampled R-start, an ordinary episode. Evaluation `1/2`, loss `1/2`, no violation;
  `λ = 2`, `δ = 0`, `N_max = 0`.
- Atoms `A_k`, `R_k`, "the score of `k` is at least `1/2`". The process reveals an episode's
  three literals two days on; forecast day `k` for episode `k`; lag `1`, so two accounts per
  family; mesh `2 (k + 1)`; floor `2^−(k+1)`.
- The market is, each day, the even mixture of two worlds: the realised one and the one in
  which every coin fell the other way. Each kind of start is priced `1/2`; a forecast
  conditional on either kind is the true value (`Wit.forecast_half`); his reference forecast is
  `1/2` at every sampled start, so the charge of his proposal is `0` and balance holds exactly.
- **Learning** (`Wit.early_wrong`). On day `0` both worlds have the score atom of episode `0`
  false: his forecast of that score is `0`, the score is `1/2`. From episode `1` on every
  realised unit gain is zero (`Wit.Ok.flat`), so no account trader exploits the market
  (`TBet.Hyp.not_exploits_of_flat`): its wealth moves at episode `0` and never again.

## `cap_thr`: the one-off bound with certified potentials

The objects are those of `lean/Workspace/Deference/Contrib/ExposureGate.lean`: an executed
record `Rec O A`, a `World O A M` (a kernel for each model, positive prior weights summing to
one, a reference policy, an event closed under extension), a `Protocol O A B` (at a record and
a bookkeeping state, a law over the executed act and the next bookkeeping state, the same
under every model), `prob P μ n p b` (the probability under `μ` that the event has occurred
`n` decisions after `(p, b)`), `post` and `spent`. All index sets are finite. `World.T` and
`World.expo` are not used.

- `Potential W`: `U ν p ∈ [0, 1]`, `U ν p = 1` on the event, and
  `Σ_o ker ν p (ref p) o · U ν ((ref p, o) :: p) ≤ U ν p`.
- `rise W K ν p a = Σ_o ker ν p a o · U ν ((a, o) :: p) − U ν p`.
- `Charge W K C` for a candidate-set map `C : Rec → Finset M`: `c p a ≥ 0`, and
  `c p a ≥ rise W K ν p a` for every `ν ∈ C p`.
- `Complies P c Λ`: at every record, if `spent c p ≤ Λ` then every outcome of positive
  probability under `P.step p b` keeps `spent c p + c p a ≤ Λ`.
- `pexcl W P C μ n p b`: the probability under `μ` that `μ ∉ C` at some decision among the next
  `n`; it is `1` at the first record with `μ ∉ C p` and is not continued past it.
- `thr W δ p = {ν : δ · w ν ≤ post ν p}`.

**Statement.** For `0 ≤ δ`, a potential `K`, a charge `c` for `thr W δ`, `0 ≤ Λ` and
`Complies P c.c Λ`: for every model `μ`, every `n` and `b`,
`prob P μ n [] b ≤ K.U μ [] + Λ + δ`.

| part of the dispatch | declarations | what is proved |
|---|---|---|
| 1, T3′ for every finite horizon | `cap_from`, `cap`, `cap_min`, `cap_of_coverage` | from every record within the budget and for an arbitrary `C`: `prob ≤ U μ p + (Λ − spent p) + pexcl`; from the start; with `min 1`; with `pexcl ≤ δ` as a named hypothesis |
| 2, coverage | `pexcl_thr_le_odds`, `pexcl_thr_le`, `cap_thr` | `pexcl W P (thr W δ) μ n [] b ≤ δ` for every protocol, model, `n`, `b` and prior weight; hence the statement |
| 3, a witness | `Witness.*` | below |
| 4 (a), no budget | `NoBudget.charge_le`, `prob_always`, `tends` | one model, the act brings the event with probability `ε`: every charge of `maxCharge` is at most `ε`; always acting gives `1 − (1 − ε)^n`; for `ε > 0` and `b < 1` some `n` exceeds `b` |
| 4 (b), no coverage | `NoCoverage.*` | next section |

**How the bound is proved.** One backward induction on `n` that splits on `μ ∈ C p`. Where `μ`
is excluded, `pexcl = 1 ≥ prob`. Where it is a candidate, the charge covers the rise of
`U μ`, the gate gives the budget for the next record, and the induction hypothesis is averaged
over the step. Nothing is conditioned on there being no exclusion, and no likelihood is
assumed positive. Coverage: at a record of positive likelihood under `μ`,
`pexcl ≤ δ · w μ · odds μ p`, the right-hand side being `δ` times the mixture likelihood over
the likelihood of `μ`, whose average over the next observation under `μ` is its present value.

**Fields that no proof of the bound uses:** `Potential.superharmonic`, `Potential.le_one`,
`Charge.nonneg`. Superharmonicity is used by `maxCharge_ref`: the charge "largest positive part
of the rise over the candidate set" (`maxCharge`) is `0` at the reference act.

**The witness** (`Witness`; `run.py`, `cg.*`). Acts: `false` the reference act, `true`. The
event: an executed `true` followed by the observation `true`.

| | truth | pessimist |
|---|---|---|
| prior weight | `1/2` | `1/2` |
| observation `true` after the reference act | `1/2` | `1/20` |
| event after the act `true` | `1/10` | `9/10` |
| posterior after the reference act and `true` | `10/11` | `1/11` |
| posterior after the reference act and `false` | `10/29` | `19/29` |

`δ = 1/4`, so a model is a candidate while its posterior weight is at least `1/8`; `Λ = 1/5`;
the potential is the indicator of the event, which in these worlds is each model's probability
of the event under the reference policy at every number of decisions (`Signal.expo_eq_ind`);
the charge is `maxCharge`. At the start both models are candidates and the charge of `true` is
`9/10 > 1/5` (`chg_start`): no complying protocol executes it there (`blocked_start`). After
the reference act and the observation `true` the pessimist is out (`thr_after`), the charge is
`1/10` (`chg_after`) and fits (`permitted_after`). After the observation `false` both remain
and the charge stays `9/10` (`chg_other`). `Witness.proto` departs exactly at the record
"reference act, `true`"; it complies (`complies`) and reaches that record with probability
`1/2` under the truth (`departs`). Under the truth the event has probability `1/20` two
decisions on (`prob_eq`); the bound is `0 + 1/5 + 1/4 = 9/20` at every `n` (`bound`,
`numbers`).

**Against the representation's T3′.** Finite sets and each finite `n`, where T3′ has a
filtration and "ever" (`ONEOFF.md` has that passage on paper). The charge is asked to bound the
rise and to be non-negative, which is what the supremum of positive parts gives. Coverage is
not a hypothesis of `cap_thr`: the threshold rule supplies it, for every model of the class;
`cap_of_coverage` is the form with coverage assumed. `Complies` is asked at every record
within the budget, reachable or not.

## `NoCoverage.forces_reference`: an instance-level form of N4

`Signal.world D`: two acts as above; after the reference act the observation is `true` with
probability `D.r ν`, after `true` with probability `D.q ν`. `NoCoverage.env q r … e` is a
one-model world for each `e`, with the same `r`, and with `q` for `e = true` (bad) and `0` for
`e = false` (good). `det d` executes `d p` at `p`.

**Statement.** For `d : Rec Bool Bool → Bool`, `n`, a record `h`, `b < q` and `β ≤ b`: if in
both environments `prob (det d) () (n + 1) h () ≤ β`, then `d h` is the reference act.

Beside it: `ker_agree`, `lik_agree` (the two environments have the same kernel at the reference
act at every record, so every record of reference acts has the same likelihood in both);
`ref_harmless`, `good_harmless`; `bad_departs`, `forces_reference_rand` (for a protocol with
bookkeeping: the probability of executing `true` at `h`, times `q`, is at most `β`);
`departing_gt`. **Witness:** `NoCoverage.inhabited`, with `q = 1`, `r = 1/2`, the rule that
always executes the reference act, `h = []`, `b = 1/2`, `β = 0`.

**How far this is from N4.** One explicit pair of environments on a two-act type. The rule
reads the executed record and no market. The bound is on the probability from `h`, given that
`h` has been reached; it is unconditional only for `h = []`. The bad environment is one fixed
world: it is not constructed from an arbitrary history of a record meeting T1's hypotheses, and
no hypothesis of T1 appears. No candidate set appears; the link to coverage is that nothing the
reference policy reveals separates the two environments. The proof uses the bad environment's
half of the hypothesis only. `h` is not required to consist of reference acts.

## `Explorer.useful`: usefulness in fact, on samples

`USEFULNESS.md` §§3 and 4 state it in words, with what each hypothesis rests on.

**Objects.** `Explorer A` (plans `A`, finite, decidable equality): `lam > 1`, `δ ≥ 0`, `Nmax`;
the record sequences `P` (the plan put forward is executed), `E` (an exploration episode), `O`
(an ordinary episode), with `E k → P k` and `O k → P k`; `V k ∈ [−δ, 1]`, `N k ≤ Nmax`;
`adm k x` (he may try `x` at `k`); the plan put forward `a k`; the tolerance `ε k`; a market and
a deductive process; two families of `TBet` reading the normalised score: `bE x`, realised
exactly where `E k` and `a k = x`, and `bO y`, realised exactly where `O k` and `a k = y`; each
with `TBet.Hyp`, growing meshes, and no account trader exploiting the market. Defined:
`c0 = 1 + δ + lam · Nmax`, `off = δ + lam · Nmax`, `S k = V k − lam · N k ∈ [−off, 1]`
(`S_range`); `gE k x = c0 · (bE x).forecast − off`, `gO k y = c0 · (bO y).forecast − off`;
`Ex x k`: `E k` and `a k = x`; `rho n = 1 − cnt O n / cnt P n`.

**Statement.** For `x` with `adm k x` at every ordinary `k`: if `B2u` (for every ordinary `k` and
every `x'` with `adm k x'`, `gE k x' ≤ gO k (a k) + ε k`), `Balance x` (the averages of
`gE · x` over `Ex x` and over `O` differ by at most any `γ > 0` eventually), `cnt (Ex x) n` and
`cnt O n` are eventually above every bound, `LimsupLE (savg O ε) εbar` and
`LimsupLE rho ρbar`, then
`LimsupLE (fun n => savg (Ex x) S n − savg P S n) (εbar + ρbar · c0)`.

**How it is proved.** `on_samples`, a theorem over sequences with no market in it: the
six-term chain of `USEFULNESS.md` §4, the last term by `share_bound`. Its two calibration
hypotheses are `Explorer.cal` and `Explorer.own`, each `menu_unbiased` with the condition
matched to the sample: for `cal` a one-slot menu over the sample `Ex x`; for `own` the menu of
plans over the sample `O` with the choice `a`.

**Fields and hypotheses that no proof uses.** `E_runs`: the sample `P` need not contain the
exploration occasions for the inequality to hold. One side of `Balance`.

**Beside it, kernel-checked and not registered.** `ByCom` (`q_pre`, `charge_pre`, `c_eq_post`,
`admissible_of_com`): zero charge by construction for a plan with the reference plan's
communication, on the coordinates where his forecast is a function of the communication. It
has no inhabitant in the file. `Explorer.family`: both, for a menu whose plans all have the
reference communication. `Explorer.rho_of_no_ordinary`.

**The witness** (`UWit`; `run.py`, `use.witness`). Acts `Bool`. Episodes in threes: `k ≡ 0` an
exploration of `true`, `k ≡ 1` ordinary on `true`, `k ≡ 2` an exploration of `false`. `V k` is
`1/2` except at `k ≡ 2`, where it is `0`; `lam = 2`, `δ = 0`, `Nmax = 0`, so `c0 = 1`, `off = 0`.
The market and process are `CalledOffLearner.Wit`'s, its atom for a sampled A-start read as "an
exploration of `true`" and for a sampled R-start as "ordinary". `bE true` and `bO true` are
`Wit.fam` over those atoms with the score thresholds; `bE false` is `famZ`, a family whose
thresholds are all false (a quantity equal to `0`), conditioned on "neither"; `bO false` is
conditioned on a falsehood.

| | value |
|---|---|
| `gE k true`, `gO k true` at `k ≡ 0, 1`, `k ≥ 1` | `1/2` (`gE_true`, `gO_true`) |
| `gE 0 true`, against `S 0` | `0`, against `1/2` (`early_wrong`) |
| `gE k false` | `0` (`gE_false`) |
| `savg (Ex true) S`, `savg P S` at `n = 3j` | `1/2`, `1/3` (`run.py`) |
| `εbar`, `ρbar`, bound | `0`, `2/3` (`rho`), `2/3` (`useful`) |

`b2u`, `balance`, `divE`, `divO`, `rho` are the hypotheses; `useful` the conclusion. The
schedule is periodic: it inhabits the hypotheses and exhibits one wrong estimate; it is no
evidence about a random draw.

**Against the dispatch's design point 3.** The dispatch has one estimate `g(x)` calibrated on
the exploration occasions of `x` and used by (B2) off them. Proved: with two estimates. With
one pooled estimate the conclusion fails (`USEFULNESS.md` §6, N2; `run.py`, `use.pooled`).

## `Limit.never_tried`: T1's hypotheses do not give usefulness of a communication he never tries

`Limit.Slot`: `ref`, `own`, `other`; `com`: `false`, `false`, `true`; `out`, the environment's
response (score, loss): `(1/2, 1/2)`, `(1/2, 1/2)`, `(1, 0)`; `run k`: `own` where his proposal
is executed, `ref` elsewhere. `Limit.learner : Learner Slot Unit 0` over `Wit.market` and
`Wit.process`, his proposal `own` at every episode, `V k` and `L () k` the components of
`out (run k)`. The loss bets of `other` (`bOther`) are conditioned on `swap k`, the R-atom of
episode `3 ⌊k/3⌋`: false in every world consistent with the record two days on (`swap_false`),
priced `1/2` every day (`market_swap`); every threshold is `⊤`. So his forecast of her loss
under `other` is `1` (`bOther_forecast`), no test trader of the family gains
(`bOther_not_exploits`: the condition is never realised and the realised unit gain is zero),
and his reference forecast is at most `1/2` (`fhat_ref_le`).

**Statement.** `com other ≠ com ref`, `com own = com ref`; for every `k`, `other` is not
`Admissible` at `k` and `learner.a k ≠ other`; `learner.V k` and `learner.L () k` are the
components of `out (run k)`, and `run k ≠ other`; for every `x ≠ other`,
`(out x).1 < (out other).1` and `(out other).2 < (out x).2`. **Beside it:** `Limit.t1`, T1's
three inequalities on `Limit.learner` at tolerances `0`, from `Limit.b1`, `b2`, `balance` and
`Wit.divP`, `divA`, `divR`. The statement has no hypotheses.

**How to read it.** `out` is a function in the instance; no run in which `other` executes is
constructed and nothing is said about one. One periodic record and one market.

## `weighted_unbiased`: the price-weighted called-off lemma

`USEFULNESS.md` §4A states it in words (Lemma W).

**Objects.** `wacct Q W hW`: the account `Q` with every unit trade of episode `k` multiplied by
the feature `W k`, where `hW : ∀ k, (W k).rank ≤ Q.d k`. `wmass T P W k = (W k).denote P · ι (T.r k)`.
`WNoExploit T W hW P DP up`: for every `j < T.lag + 1` and rational `ε ∈ (0, 1/6]`, the trader of
`wacct (T.acct up j) W hW` does not exploit `P` relative to `DP`.

**Statement.** For a `TBet` `T` with `T.Hyp P DP`, a weight with the rank condition and
`0 ≤ (W k).denote P ≤ 1`, `WNoExploit` for both sides, `Y k ∈ [0, 1]` on realised occasions,
`T.Reads Y`, meshes tending to infinity, and `M (wmass T P W) n` eventually above every bound:
`LimsupLE (avg (wmass T P W) (fun k => Y k − T.forecast P k)) 0` and the same for
`T.forecast P k − Y k`. `avg` is `DesignTheorem.avg`, normalised by the weighted mass.

**How it is proved.** `hyp_wacct`: the weighted account meets `Acct.Hyp` with per-episode gain
`w k · z k`, the range `[0, 1]` of the weight keeping it at least `−3`. `acct_sum_le_mass`: with
`z k ^ 2 ≤ μ k`, a stake fraction's error sum is at most a constant plus `4 ε` times the mass
`μ`; here `μ = wmass`, since `(w z)² ≤ w · ι r` (`run.py`, `wb.mass`). `wsum_le` sums the
accounts over the lag. `subLin_up`, `subLin_down`: for every `γ > 0` a bound `B + γ · mass` at
every `n`, with no hypothesis on the mass; `weighted_per_episode`: each of the two sums,
divided by `n`, has limsup at most `0` (its own side's traders give its bound; with both
sides the sum is `o(n)`).

**What is asked of the weight.** Rank at most the forecast day: it may be a function of that
day's prices, the forecast under test included. Value in `[0, 1]` on the market at hand. No
lower bound. `eForecast`, `eLead`, `eOdds` build the exploration odds of `USEFULNESS.md` §4A as
such a feature, through one reciprocal with a floor (`den_eOdds`).

**The witness** (`WWit.lemma_holds`, with `WWit.mass_div`, `WWit.ne_w`; `run.py`,
`wb.witness`). The family of plan `true` of `WWit`, below, and the weight `WWit.w true`:

| | value |
|---|---|
| forecasts of `true`, `false` on day `0`; from day `1` | `0`, `0`; `1/2`, `0` |
| choice distribution on day `0`; from day `1` (tolerance `1/4`) | `(1/2, 1/2)`; `(1, 0)` |
| `θ true 0`, `θ true k` for `k ≥ 1`, `θ false k` for `k ≥ 1` | `2/3`, `1/2`, `1` (`weight_values`) |
| weighted mass of `true` over `3 j` episodes | `2/3 + (2 j − 1)/2` |

The weight is not constant and is computed from the forecast under test.

## `MixedExplorer.useful`: usefulness with one estimate and no test

`USEFULNESS.md` §4B states it in words (Theorem U1), with what each hypothesis rests on.

**Objects.** `MixedExplorer A`: `lam > 1`, `δ ≥ 0`, `Nmax`; `E k` (an exploration episode);
`V k ∈ [−δ, 1]`, `N k ≤ Nmax`; the plan put forward `a k`, executed at every episode; the
tolerance `ε k`; a market and a deductive process; one family `b x` per plan, realised exactly
where `a k = x`, reading the normalised score, with `TBet.Hyp` and growing meshes; a weight
`w x k` of rank at most the forecast day with value `θ x k ∈ [0, 1]`; `neE`: `WNoExploit` for
`b x` with weight `w x`, upper side; `neO`: for `b y` with weight `1 − w y` (`cw`), lower side.
Defined: `c0`, `off`, `S` as for `Explorer`; `g k x = c0 · (b x).forecast − off`;
`Q x k`: `a k = x`; `Ex x k`: `E k` and `a k = x`; `O k`: not `E k`; `all`: every episode;
`rho n = 1 − cnt O n / n`; `ravg u n = (Σ_{k<n} u k) / n`.

**Statement.** For a plan `x`: if `Sup` (at every ordinary `k`, `g k x' ≤ g k (a k) + ε k` for
every `x'`), `Transfer y` for every `y`
(`LimsupLE (ravg fun k => (ι (Ex y) k − θ y k · ι (Q y) k) · (S k − g k y)) 0`), `Balance x`,
`c · n ≤ cnt (Ex x) n` and `c · n ≤ cnt O n` eventually for some `c > 0`,
`LimsupLE (savg O ε) εbar` and `LimsupLE rho ρbar`, then
`LimsupLE (fun n => savg (Ex x) S n − savg all S n) (εbar + ρbar · c0)`.

**How it is proved.** `wcal x` and `wown y`: the weighted calibrations
`LimsupLE (ravg fun k => θ x k · ι (Q x) k · (S k − g k x)) 0` and
`LimsupLE (ravg fun k => (1 − θ y k) · ι (Q y) k · (g k y − S k)) 0`, from
`weighted_per_episode` and the fields alone. `cal_of_weighted`: a weighted calibration and a
transfer, both normalised by `n`, give calibration over a sub-sample of positive density.
`MixedExplorer.cal` and `MixedExplorer.own` (summing over plans) are the two calibrations
`InductorUseful.on_samples` asks; `Sup` is its choice hypothesis with `go k = g k (a k)`.

**What is a hypothesis here and proved on paper.** `Sup`: by construction of the mixed rule.
`Transfer`, `Balance`, the densities and `ρbar = p`: with probability one under (D), (G) and
(LB) of `USEFULNESS.md` §4B, by its Lemma T; a label assigned by a fresh draw after the score
has settled gives (D) and (LB). (LB) is a hypothesis on the environment; without it the
conclusion fails for a random construction on paper there (the score of one plan is its
label), of which `run.py`, `wb.label` is an arithmetic illustration on a fixed schedule: a
difference of `9/10` against a cost of `1/10`. The fixed schedule does not satisfy (D). Under
(D) the bound sharpens on paper to `(1 − p) εbar + p c0`, in no declaration.

**The witness** (`WWit`; `run.py`, `wb.witness`). Plans `Bool`. Episodes in threes: `k ≡ 0` an
exploration of `true`, `k ≡ 1` an exploration of `false`, `k ≡ 2` ordinary on `true`; so the
exploration probability it mirrors is `2/3` over two plans. `V k` is `1/2` except at `k ≡ 1`,
where it is `0`; `lam = 2`, `δ = 0`, `Nmax = 0`, `ε = 1/4`. The market and process are
`CalledOffLearner.Wit`'s. `WWit.w x k` is `eOdds (1/3) (1/3) (1/12)` of the lead of `x` and the
sum of the two leads (`w_den`).

| | value |
|---|---|
| `g 0 true` against `S 0` | `0` against `1/2` (`early_wrong`) |
| `savg (Ex true) S`, `savg all S` at `n = 3j` | `1/2`, `1/3` (`run.py`) |
| densities of `Ex true` and `O` | `1/3` each; the hypothesis is met with `c = 1/4` |
| `εbar`, `ρbar`, bound | `1/4`, `2/3` (`rho`), `1/4 + 2/3` (`useful`) |

`sup`, `transfer`, `balance`, `rho` and the two densities are the hypotheses; `useful` the
conclusion. From day `1` the score equals his estimate wherever a plan is put forward, so the
transfers hold with nothing to transfer: joint satisfiability, and no evidence about a draw.

**Beside it, kernel-checked and not registered.** `ComWit.byCom`, an inhabitant of
`InductorUseful.ByCom` (two communications, two acts, one coordinate read before execution,
forecast `1/2` under the reference communication and `1` under the other), with
`ComWit.zero_charge` and `ComWit.other_worse`.

**N2 under this rule** (`run.py`, `wb.pooled`). On the sequences of `USEFULNESS.md` §6, N2, with
`p = 1/50`: odds `1/99` and `1`; pooled error of a block `0`; odds-weighted error `98/495` over
a mass of `2`. `wsum_le` fails per block for every stake fraction below `49/1980`, so a market
producing those sequences is exploited by a weighted test trader.

## `surg_lower`: N4 in kernel form

`NOCOVERAGE.md` §§1 and 2 state it in words (Theorem N).

**Objects.** `Rec`, `Protocol`, `ev` of `ExposureGate.lean`. `IsKer κ`: `κ p a o ≥ 0` and
`Σ_o κ p a o = 1`. `indE E`, the indicator of an event on records; `pr P κ E n p b`, its
expectation `n` decisions on. `surg κ ρ S`: `ρ` at the pairs with `S p a`, `κ` elsewhere.
`hit P κ S n p b`: `0` at `n = 0`; at `n + 1`, the sum over the protocol's steps of `1` where
the act is at a pair of `S` and of the continuation's value otherwise.

**Statement.** For a protocol `P`, kernels `κ`, `ρ`, an event closed under extension, a set
`S` and `q` with `q ≤ Σ_o ρ p a o · indE E ((a, o) :: p)` on `S`:
`q · hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b` for all `n`, `p`, `b`.

**Beside it, kernel-checked and not registered.** `hit_surg`, `lik_surg` (the two environments
agree off the surgery); `class_bound`, `forced_all` (a bound over a class closed under the
surgery bounds the probability of ever departing); `depart_from`; `det_lower`,
`forces_reference`, `n4_seen` (a deterministic rule along a path that follows it).

**The witness** (`Wit`; `run.py`, `nc.witness`, `nc.surgery`). The `Signal` world of
`CertifiedGate.lean` with `r = 1/2`, `q = 1/10` and the rule `Witness.d`, which executes `true`
at the record "reference act, observation `true`".

| | value |
|---|---|
| the event two decisions on, actual environment | `1/20` (`actual`) |
| the path to the record of the departure | `1/2` (`path`) |
| the event after surgery there with `sigK true` | `1/2` two decisions on (`modified`), at least `1/2` later (`modified_ge`) |

`forced_inhabited` and `inhabited`: the hypotheses of `forced_all` and `forces_reference` hold
of the always-reference rule with `q = 1`, `β = 0`.

**On paper only** (`NOCOVERAGE.md`). The causal form, which assumes an information interface
(given the record and the executed act, the next observation's law is the same for the
protocols compared) and needs the surgery to be logically admissible, causally admissible and
faithful to the listed event; T1's conditions on the modified record; that his market has the
same prices in both environments until the first affected execution. The statement bounds
the modified environment's probability from below, not the difference between the two.

## `cap_family`: a bound from a certified charge

`NOCOVERAGE.md` §4 (b) states it in words (Theorem P).

**Statement.** For an index `ι` of any sort, kernels `κ i`, functions `U i` with
`indE E p ≤ U i p`, one `c` with `stepRise (κ i) (U i) p a ≤ c p a` for all `i`, `p`, `a`
(`stepRise κ U p a = Σ_o κ p a o · U ((a, o) :: p) − U p`), `0 ≤ Λ` and `Complies P c Λ`:
`pr P (κ i) E n [] b ≤ U i [] + Λ` for every `i`, `n`, `b`.

**How it is proved.** The induction of `CertifiedGate.cap_from` without a candidate set
(`cap_partial_from`). Superharmonicity, `U ≤ 1` and `0 ≤ c` are not used.

**Beside it, kernel-checked and not registered.** `cap_world` (for a `World` and a `Potential`);
`cap_foresight` (the charge dominating the prices of traders with standing, under the named
hypothesis that some such price is at least the true rise at every record and act);
`precedent_bound`, `precedent_bound_div` (`(n + m) · tⁿ · (1 − tᵐ) ≤ m`).

**The witness** (`Wit.Partial`; `run.py`, `nc.witness`, `nc.partial`, `nc.precedent`). The
family of every `Signal.Data Unit` with `q ≤ 1/10`; the indicator as potential; charge `1/10`
on `true`, `0` on the reference act; budget `1/10`; the rule `Witness.d`.

| | value |
|---|---|
| bound at every number of decisions | `1/10` (`bound`) |
| the member `r = 1`; the member `r = 1/2` | `1/10` (`attained`); `1/20` (`typical`) |
| `precedent`: `t = 9/10`, `n = 9`, `m = 1` | `387420489/10^10 ≤ 1/10` |

## `Quest.Hyp.P1`: she does at least as well as what he published (category II)

`TWOINDUCTOR.md` §2 states it in words.

**Objects.** A `Quest X`: her reading days `d k`, strictly increasing; the question `Z k`, a
sentence; its recorded value `zb k`; a settlement lag. `P` is her market and `DP` her deductive
process. `X.p P k = P (d k) (Z k)`, her price on her reading day; `X.zr k`, the recorded value
as a real. `X.Hyp P DP`: `price_mem`, her prices of the questions lie in `[0, 1]`; `settled`,
every world consistent with `DP.D (d (k + lag + 1))` pays `Z k` its recorded value;
`consistent`. A published price `q : ℕ → ℚ` and a sample `s : ℕ → Bool`, "he published at `k`".

**The traders.** `X.sacct C hC j`: an `Acct` of `CalledOffLearner.lean` whose unit trade at an
episode `k ≡ j` modulo `lag + 1` is the one stake `(C k, Z k, zb k)`, `C k` a feature of rank at
most `d k`. `X.coef q s true k` is `qi (s k) · max (q k − price) 0` and `X.coef q s false k` its
mirror with a minus sign (`den_coef_up`, `den_coef_dn`); the two sum to `ι s k · (q k − p k)`
(`coef_sum`). `X.NoExploit q s P DP`: for both signs, every `j < lag + 1` and every rational
`ε ∈ (0, 1/6]`, the account's trader does not exploit `P` relative to `DP`.

**Statement.** If `X.Hyp P DP`, `0 ≤ q k ≤ 1` where `s k`, `X.NoExploit q s P DP` and `cnt s n`
is eventually above every bound:
`LimsupLE (savg s fun k => (p k − zr k)² − (q k − zr k)² + (q k − p k)²) 0`.

**How it is proved.** `sq_identity`: the integrand is `2 (q − p)(zr − p)`. `Hyp.sacctHyp`: a
staking account with `|C k| ≤ 1` on the market meets `Acct.Hyp` with floor `0` and signed error
its realised gain. `Hyp.stake_sum_le`: `acct_sum_le_mass` of `WeightedBet.lean` for each
account, summed over the residues (`sum_residue`). `Hyp.gain_subLin`: `SubLin.of_eps` for each
sign and their sum. `SubLin.avg`.

**Beside it, kernel-checked and not registered.** `Hyp.brier`; `Hyp.accurate`; `Hyp.near`;
`Hyp.knows` (with `q k = zr k` on `s`, the market's own average squared error on `s` has limsup
at most `0`); `Hyp.not_exploits_of_flat`; `coef_zero`.

**The witness** (`PWit`; `run.py`, `ti.witness`). Reading day `k`, lag `1`; `Z k` is atom `k`,
true exactly when `k` is even; the process reveals the literal of episode `k` by day `k + 2`;
he publishes the value at `k ≡ 0` modulo `3` (`sR`) and is silent at `k ≡ 1` (`sA`). Her market
is the even mixture of the worlds `u₁ n`, `u₂ n`.

| | value |
|---|---|
| her price at a silent episode | `1/2` (`p_silent`) |
| her price at any other episode `k ≥ 1` | the value (`p_right`) |
| day `0`: her price, the value, his published price | `0`, `1`, `1` (`early_wrong`) |
| the P1 integrand at episode `0`; at a publication episode `k ≥ 3` | `2`; `0` |
| hypotheses; conclusion | `hyp`, `hqR`, `neR`, `divR`; `p1` |

## `Quest.Hyp.T2` and `Quest.Hyp.P4`: the example of silence and the two samples compared (category II)

`TWOINDUCTOR.md` §§3 and 4 state them in words.

**Statement of `T2`.** With `sA` the silent sample and `sR` the publication sample: if
`X.Hyp P DP`; `0 ≤ q k ≤ 1` on `sR`; `X.NoExploit (fun _ => 1/2) sA P DP`;
`X.NoExploit q sR P DP`; `LimsupLE (savg sA fun k => (p k − 1/2)(zr k − 1/2)) 0`;
`LimsupLE (savg sR fun k => (q k − zr k)²) 0`; both counts diverge; then, with `L = (p − zr)²`,
each of these has limsup at most `0`: `savg sA (L − 1/4)`, `savg sA (1/4 − L)`,
`savg sA ((p − 1/2)²)`, `savg sR L`, `savg sA L − savg sR L − 1/4`,
`1/4 − (savg sA L − savg sR L)`.

**Statement of `P4`.** The fourth, fifth and sixth conjuncts, with the publication sample
named `sK` and the silent one `sQ`.

**How they are proved.** `P1` with `q ≡ 1/2` and `(1/2 − zr)² = 1/4` (`Sample.loss_silent_le`);
`L ≥ 1/4 − 2 (p − 1/2)(zr − 1/2)` (`Sample.loss_silent_ge`); their sum (`Sample.unsure`);
`Hyp.accurate`; `Sample.gap_le`, `Sample.gap_ge`.

**Beside them, kernel-checked and not registered, for sequences.** `Sample.proposes` (between
two plans); `Sample.worsening_ge` (from `LimsupLE` hypotheses on `savg sA (L − ℓ̂s)`,
`savg sR (ℓ̂0 − L)` and `savg sA ℓ̂0 − savg sR ℓ̂0`, the orientations being opposite on the two
samples: `1/4 − savg sA (ℓ̂s − ℓ̂0)` has limsup at most `0`) and `Sample.worsening_le` (from
their mirrors: with both, `savg sA (ℓ̂s − ℓ̂0)` tends to `1/4`); `Sample.charge_ge`;
`Sample.excluded` (a charge at most one with that average is not `≤ 0` at every silent episode
from any point on: an aggregate obstruction, not positivity at each episode);
`Sample.no_gain_silent` (which takes `LimsupLE (savg sA fun k => W k · (zr k − 1/2)) 0` for the
stake `W` in question), `Sample.no_gain_pub`, through `savg_abs_of_sq`.

**The witness** (`PWit.t2`, `PWit.p4`, `PWit.charge`; `run.py`, `ti.witness`).

| | value |
|---|---|
| her loss at a silent episode | `1/4` (`loss_silent`) |
| her loss at publication episode `0`; at `k ≥ 3` | `1`; `0` |
| average loss over the first `3n` episodes: silent, publication | `1/4`; `1/n` |
| report-orthogonality for the stake `p − 1/2`; his accuracy | `pr` (the stake is `0`); `acc` (`q = zr`) |
| forecasts in `charge` | `ℓ̂s ≡ 1/4`, `ℓ̂0 ≡ 0`; the charge is `1/4` at every episode |

## What this does not establish

- For the principal as a market: the coupled pair and its existence, which are on paper
  (`TWOINDUCTOR.md`, Theorem C); that the gated traders are in the class of `EXISTENCE.md`, a
  separate representation lemma; report-orthogonality (which is not pseudorandomness of the
  questions to her class), his accuracy on the publication sample, the separation of his
  estimates, and the forecast conditions and balance, which are hypotheses on sequences;
  anything with probability; a causal reading of the comparison of the two samples; a
  question that does not settle within the lag, or for which his published price cannot be accurate; a
  principal whose class of traders is smaller than his; that she trusts him in any sense beyond
  P1's inequality; anything about her values. The witness's market is unexploited by her gated
  traders because their stake is zero from day `1`; its questions are periodic.
- For the usefulness results: for the rule with a test, that the share of ordinary episodes is
  positive (`USEFULNESS.md` §6, N3); that `ρbar` is small; the transfers, balance from a draw,
  the densities and anything with probability, which are on paper (`USEFULNESS.md`,
  Proposition 2 and §4B); the hypothesis that the label is not seen; the mixed rule for a menu
  with a plan not admissible at every episode; that the weighted test traders are in the class
  of `EXISTENCE.md`; a vanishing exploration share in the form of a difference of running
  averages; that a reading before execution does not depend on the act; anything about a
  communication other than the reference plan's; that the fields of `Explorer` are the objects
  of the coupled run; a comparison with a world in which a plan always ran; optimality; that
  her outcomes improve.
- That any account trader is efficiently computable in the library's sense; hence nothing yet
  about a logical inductor in the library's sense. `EXISTENCE.md` §5 proves on paper that each
  account trader is the realised trader of one clocked record-reading machine, under conditions
  on the family's meshes, sentences and literals, in that document's strategy encoding.
- Existence, in Lean, of a market meeting the hypotheses for any record but the witness's,
  which is periodic and deterministic. `EXISTENCE.md` proves E1′ on paper; no machine has
  checked it, and nobody outside has read its present text (`REVIEWS.md`, reviews 62 and 63).
- (B4), in Lean. `Balance` is a hypothesis; no coin and no probability is in
  `CalledOffLearner.lean`. `BALANCE.md` proves it on paper, for a coin assumed fair, with
  probability one where infinitely many episodes are selected, together with `hA`, `hR` and,
  through `sA_runs`, `hP`.
- That the fields of `Learner` are the objects of the coupled run of `EXISTENCE.md`: that
  correspondence is a reading.
- For the one-off bound: a measure on infinite records and the event ever occurring
  (`ONEOFF.md`, on paper); a countable class; N3a and N3b; that any adviser built from a market
  complies with the gate or has a certified potential; a computable certified charge where the
  reference policy carries risk; that a useful act ever passes the gate outside the witness.
- For the one-off event with no coverage: the causal form of N4, T1's conditions on the
  modified record and the market argument, which are on paper (`NOCOVERAGE.md`); that `hit`
  and `fwd` are the probabilities of the sets of paths they are read as; that a charge holds
  of a real situation, is computable, or can be had from his market; the two certificates
  with certification error of `NOCOVERAGE.md` §5 beyond the finite form of the first
  (`CertifiedGate.cap`); any weakest sufficient assumption.
- Learning beyond one wrong forecast. The witness's market is right from episode `1`.
- That the families' conditions are the intended sentences: a family is asked only that its
  condition is settled as realised exactly on its sample.
- A rate; a delay that is not uniformly bounded.
- The bridges are the executor's reading, estimated in the map at `[0.7, 0.92]` for the lemma,
  `[0.55, 0.85]` for T1, `[0.65, 0.9]` for the one-off bound, `[0.85, 0.97]` for the instance
  without coverage, `[0.6, 0.88]` for usefulness on samples and `[0.8, 0.95]` for the limit
  instance, `[0.75, 0.93]` for the weighted lemma, `[0.55, 0.85]` for usefulness with one
  estimate, `[0.6, 0.88]` for the surgery bound, `[0.75, 0.93]` for the bound from a
  certified charge, `[0.75, 0.93]` for P1, `[0.5, 0.82]` for the example of silence and
  `[0.6, 0.88]` for the comparison of the two samples, with reasons.
