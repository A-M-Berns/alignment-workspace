# Verification register: the lemma for a menu, and T1's three inequalities

Two registered results, both in `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`
(namespace `Workspace.Deference.Contrib.CalledOffLearner`), both `lean-proved`, both answering
item 187 in part. The lemma in its smallest form is registered separately and its register is
`CURRENT.md`. Names are provisional.

| claim | statement of record |
|---|---|
| `called-off-bet.menu-unbiased-in-unit-interval` | `menu_unbiased` |
| `design.inductor-learner-three-inequalities` | `Learner.T1` |

## How to rerun

- Lean: from `lean/`, `lake build Workspace.Deference.Contrib.CalledOffLearner`. The file ends
  with a `#print axioms` line for each of its 195 declarations; 163 report
  `[propext, Classical.choice, Quot.sound]`, 13 `[propext, Quot.sound]` and 19 no axiom. No
  `sorry`, no `axiom`, no `maxHeartbeats`. `python3 tests/audit_axioms.py` at the repository
  root re-elaborates it.
- Exact arithmetic: `python3 run.py` in this directory (22 checks), or `python3 tests/run.py`.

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

## What this does not establish

- That any account trader is efficiently computable; hence nothing yet about a logical
  inductor in the library's sense.
- Existence of a market meeting the hypotheses for any record but the witness's, which is
  periodic and deterministic. E1′ is a target.
- (B4). `Balance` is a hypothesis; no coin and no probability is in the file.
- Learning beyond one wrong forecast. The witness's market is right from episode `1`.
- That the families' conditions are the intended sentences: a family is asked only that its
  condition is settled as realised exactly on its sample.
- A rate; a delay that is not uniformly bounded; usefulness; anything about a principal who is
  an inductor.
- The bridges are the executor's reading, estimated in the map at `[0.7, 0.92]` for the lemma
  and `[0.55, 0.85]` for T1, with reasons.
