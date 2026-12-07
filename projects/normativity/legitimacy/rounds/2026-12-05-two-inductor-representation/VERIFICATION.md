# Verification register: the lemma for a menu, T1's three inequalities, the one-off bound, and usefulness on samples

Six registered results, all `lean-proved`. Two are in
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean` (namespace
`Workspace.Deference.Contrib.CalledOffLearner`) and answer item 187 in part; two are in
`lean/Workspace/Deference/Contrib/CertifiedGate.lean` (namespace
`Workspace.Deference.Contrib.CertifiedGate`) and answer items 190 and 196 in part; two are in
`lean/Workspace/Deference/Contrib/InductorUseful.lean` (namespace
`Workspace.Deference.Contrib.InductorUseful`) and answer item 189 in part, with
`USEFULNESS.md` their statement in words. The lemma in
its smallest form is registered separately and its register is `CURRENT.md`. Names are
provisional.

| claim | statement of record |
|---|---|
| `called-off-bet.menu-unbiased-in-unit-interval` | `menu_unbiased` |
| `design.inductor-learner-three-inequalities` | `Learner.T1` |
| `gate.certified-potential-bound` | `cap_thr` |
| `gate.no-coverage-forces-reference` | `NoCoverage.forces_reference` |
| `design.inductor-usefulness-on-samples` | `Explorer.useful` |
| `design.untried-communication-limit` | `Limit.never_tried` |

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
- Exact arithmetic: `python3 run.py` in this directory (56 checks), or `python3 tests/run.py`.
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

## What this does not establish

- For the usefulness results: that the share of ordinary episodes is positive, or `ρbar`
  small (`USEFULNESS.md` §6, N3); balance from a draw, the divergences and anything with
  probability, which are on paper (`USEFULNESS.md`, Proposition 2); a vanishing exploration
  share; that a reading before execution does not depend on the act; anything about a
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
- N4 as the representation states it, and T4.
- Learning beyond one wrong forecast. The witness's market is right from episode `1`.
- That the families' conditions are the intended sentences: a family is asked only that its
  condition is settled as realised exactly on its sample.
- A rate; a delay that is not uniformly bounded; anything about a principal who is an
  inductor.
- The bridges are the executor's reading, estimated in the map at `[0.7, 0.92]` for the lemma,
  `[0.55, 0.85]` for T1, `[0.65, 0.9]` for the one-off bound, `[0.85, 0.97]` for the instance
  without coverage, `[0.6, 0.88]` for usefulness on samples and `[0.8, 0.95]` for the limit
  instance, with reasons.
