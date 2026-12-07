# The design theorem for logical inductors: where it stands (2026-12-06)

**Verdict of the round.**
T1-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-THE-ONE-OFF-BOUND-IN-FINITE-FORM —
the three inequalities of the design theorem for one inductor are kernel-checked for a market that
the test traders do not exploit; that such a market exists for a causally generated record, that the
test traders are in the class it is built against, and that the coin gives balance, are proved on
paper, checked by no machine, and repaired after one outside mathematical review whose answer nobody
outside has read; the one-off theorem with certified potentials is kernel-checked in a finite form.
Closed, each as a declaration registered lean-proved, reopening if the lean job fails on it after a
change of the pin in lean/lakefile.toml: in lean/Workspace/Deference/Contrib/CertifiedGate.lean,
cap_thr (gate.certified-potential-bound): with a certified potential of each model, a certified
charge over the models whose posterior weight is at least a fraction delta of their prior weight,
and a lifetime budget kept at every record, the probability of the listed event under any model is
at most its potential at the start plus the budget plus delta, at every number of decisions, proved
by stopping at the first exclusion, with a two-model witness in which the gate blocks an act and
permits it after an observation that removes the pessimistic candidate; and
NoCoverage.forces_reference (gate.no-coverage-forces-reference), an instance-level form of the
necessity of coverage on one explicit pair of environments. Closed earlier and unchanged:
menu_unbiased and Learner.T1 of CalledOffLearner.lean
(called-off-bet.menu-unbiased-in-unit-interval, design.inductor-learner-three-inequalities) and
Bet.unbiased of CalledOffBet.lean (called-off-bet.unbiased-on-realised-occasions). Living notes,
proofs on paper: EXISTENCE.md (one computable function of the revealed stages that no clocked
record-reading trader of a fixed enumeration exploits along any stage sequence, each step proved
there directly; each test trader is the realised trader of one machine of the enumeration on every
record with stable literals revealed by the settlement deadline, when forecast days, meshes and
sentences are computable in time polynomial in the day of use and every mesh used on a day is
polynomially bounded in that day, in the document's own strategy encoding), BALANCE.md (balance and
the divergence of the three counts with probability one where infinitely many episodes are selected,
for a coin assumed fair given everything generated before it) and ONEOFF.md (the bound for the event
ever occurring; what an executable gate needs). Open: an outside reading of the repaired paper
proofs, and the correspondence of the Lean learner's fields with the coupled run, which is a reading
(item 91, item 187); the one-off bound on infinite records and for a countable class in Lean, and a
computable certificate (item 190); N4 in general and T4 (item 196); an inductor usefulness result
(item 189); and everything about a principal who is herself an inductor.

`VERIFICATION.md` is the register of the four results of `CalledOffLearner.lean` and
`CertifiedGate.lean`; `EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` are the proofs on paper; the
section below is the register of the lemma in its smallest form.

## The lemma: verification register

**Claim.** `called-off-bet.unbiased-on-realised-occasions`, class `lean-proved`, in
`projects/normativity/CLAIMS.md`. Statement of record:
`Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased` in
`lean/Workspace/Deference/Contrib/CalledOffBet.lean`. It answers item 187 in part.

**Objects.** A `Bet`: forecast days `d k`, strictly increasing; sentences `φ k` (the target) and
`ψ k` (the condition) of the pinned library; rational floors `η k` with `0 < η k ≤ 1`; Boolean
sequences `r k` (the condition is realised) and `y k` (the target holds, read only where `r k`).
A market `P : History` and a deductive process `DP`. With `a k = P (d k) (φ k ⋏ ψ k)` and
`b k = P (d k) (ψ k)`, the forecast is `forecast k = min 1 (a k / max (b k) (η k))`: the
conditional forecast of `REPRESENTATION.md` §1 with the floor a declared sequence.

**The traders.** `Bet.calledOff B up ε`, one for each side `up` and rational `ε`, a
`LogicalInduction.Trader` defined from the bet and from no market. On day `d k` it stakes
`ε · wealth k`; on other days it does nothing. `wealth k` is the product over `j < k` of
`1 + ε · (realised unit gain of episode j)`, an expressible feature of the prices of days
`d j`, `j < k`, in which the realised indicators are rational constants. With `up = true` it
buys `φ k ⋏ ψ k` and sells `forecast k` shares of `ψ k`, both scaled by the gate
`max 0 (1 − max 0 (a − max b η) / η)`; with `up = false` it sells `φ k ⋏ ψ k` and buys
`forecast k` shares of `ψ k`. Every coefficient has rank at most the day (`Bet.rank_trades`).

**Hypotheses** (`Bet.Hyp B P DP`, all five, and the hypothesis on the traders).

1. `floor_summable`: the partial sums of `η` are bounded.
2. `price_nonneg`: `0 ≤ a k` and `0 ≤ b k` for every `k`.
3. `settled`: every world consistent with `DP.D (d (k + 1))` has `ψ k` true exactly when `r k`,
   and `φ k ⋏ ψ k` true exactly when `y k` and `r k`.
4. `consistent`: every stage `DP.D n` has a consistent world.
5. `diverges`: for every `C` the realised count `cnt r n` is eventually at least `C`.
6. For both sides and every rational `ε` with `0 < ε ≤ 1/6`, `calledOff B up ε` does not exploit
   `P` relative to `DP` (`LogicalInduction.Trader.Exploits`).

**Conclusion.** `LimsupLE (savg r (fun k => ι y k − forecast k)) 0` and
`LimsupLE (savg r (fun k => forecast k − ι y k)) 0`: over the `k < n` with `r k`, the average of
the target's indicator less the forecast has limsup at most `0` and liminf at least `0`.
`savg` is `DesignExploration.savg`, normalised by the realised count; `LimsupLE` is
`DeconfusingCorrigibility.LimsupLE`. No hypothesis mentions the density of the realised
occasions among the episodes.

**Against the dispatch's statement.** The dispatch asks for the conclusion from two traders, one
per side. Proved: from a family, one per side and rational `ε` in `(0, 1/6]`. One trader gives
`limsup ≤ 4 ε` for its side (`Bet.bias_le_eps`), and that is all two traders give. The
representation's test traders are indexed by a rational `ε` (`REPRESENTATION.md` §1,
*Stronger*), so the hypothesis of T1, that none of the test traders exploits him, is the
hypothesis here; a single trader mixing the stake fractions is not constructed. Added
hypotheses: 2, 4, and `η k ≤ 1`. A logical inductor meets 2: `ComputableMarket` puts every price
in `[0, 1]`. 4 is a property of the process and holds for any record whose revealed sentences
are true in one world; the library's feedback theorems take it too (`hworld`). The floor is the
designer's. A logical inductor meets 6 when the called-off traders are efficiently computable
(`Bet.unbiased_of_inductor`, which assumes exactly that); for a record that an efficient program
computes this is expected and is not proved, and for a record that no program computes it is
item 91.

**The four points of `READING.md` §9.**

- (a) *The trader reads each realised value in time.* Holds in the form: the realised indicators
  of episodes before `k` are constants of the day-`d k` strategy. One position is open at a time,
  settled before the next forecast day; several open positions are not treated.
- (b) *The deductive process contains those facts by then.* Hypothesis 3; with it the net worth
  in every plausible world is the settled wealth less one plus the last stake's gain in that
  world (`Hyp.netWorth_decomp`), and is at least `−1` (`Hyp.bddBelow`).
- (c) *The trade is continuous where the condition's price is near zero.* Holds: the floor is
  inside the forecast, and where it binds the buying side pays at most `η k` (`cost_bounds`).
  **One sentence of the sketch is false**: that in the capped case each direction of the trade
  has cost of the favourable sign. Where `a > max b η` the forecast is `1`, the buyer pays
  `a − b > 0`, and the payoff `1_ψ (1_φ − 1)` is at most zero. The gate repairs it: the buying
  side's cost is at most `2 η k` at every price (`gate_cost`, `gain_ge`), and the gate is `1`
  wherever the forecast is below `1`, so nothing is lost on the occasions that matter. The
  sketch's separate trader buying `ψ k` is not needed: the theorem is about the floored
  forecast, and no hypothesis keeps the condition's price above the floor. Incoherent prices
  need no hypothesis.
- (d) *A `[0, 1]`-valued quantity through its thresholds.* Not treated.

**Witness.** `Witness.bet`, `Witness.market`, `Witness.process`: day `k` is the forecast day of
episode `k`; the condition is atom `k`, realised exactly when `k` is a power of two; the target
is `⊤`; `η k = 2^−(k+1)`; the process reveals by day `n` the literal of each atom below `n`; the
market prices every sentence at its truth value in the realised world. `Witness.hyp` is
hypotheses 1 to 5 and `Witness.not_exploits` is 6. The realised count before `n` is at most
`Nat.log 2 n + 1` (`Witness.count_le_log`), so the realised occasions have density zero, and at
least `j` before `2 ^ j` (`Witness.le_count`). `Witness.unbiased` is the conclusion on it. On
this market every forecast error is zero and every trader's settled wealth stays `1`: it
inhabits the hypotheses and exhibits no learning.

**What the check verifies, and how to rerun it.** The Lean kernel accepts every declaration of
the file, and each `#print axioms` line reports a subset of `propext`, `Classical.choice`,
`Quot.sound`. From `lean/`: `lake build Workspace.Deference.Contrib.CalledOffBet`. The audit:
`python3 tests/audit_axioms.py`. The registry line: `python3 -m checkers.run` on
`projects/normativity/CLAIMS.md`.

**Not shown.** That any trader of the family is efficiently computable. Existence of a market
meeting hypothesis 6 other than the witness's. A menu of exclusive conditions; positions open
over a lag or a delay; a `[0, 1]`-valued target; hence none of (L1), (L2), (L3) as the design
theorem states them. Any rate: the constant in `Hyp.sum_le` is the logarithm of a bound on the
trader's wealth that non-exploitation supplies and nothing computes. That the family in `ε` can
be replaced by one trader per side.

## What is read and what is inferred

`READING.md` marks each inference as an assessment. Read: every statement quoted from the paper,
the library and the workspace's Lean. Inferred: that a property forced by fixed traders is
uniform in the adviser's trader class; the fate of each result of the trust-between-inductors
notes under the ruling that her unadvised prices are not the standard. `REPRESENTATION.md` §5
marks each target as not proved or names what stands for it; the statements of E1′, T3′, N4
and T4 follow `intake/REPRESENTATION-amendments-2.md` and design review 61 (`REVIEWS.md`), and
the repairs marked *proposed* there have been read by no reviewer. `EXISTENCE.md` §9 lists what
of the paper and the library was read for the existence proof and what was not. Mathematical
review 62 read the three proofs on paper without the paper's wording or the library's
declarations; `REVIEWS.md` maps each of its findings to the section that answers it.

## What is open

1. An outside reading of `EXISTENCE.md` as repaired after review 62 (`REVIEWS.md`). What it
   leaves: the correspondence of `Learner`'s fields with the coupled run is a reading of the
   Lean definitions; the test traders' membership is in the document's strategy encoding and
   not the library's; computability of the market is an explicit terminating procedure and is
   formalised against no machine model; no Lean declaration covers the exploitation step for a
   sequence of traders that depends on the path (item 91).
2. An outside reading of `BALANCE.md` as repaired; that infinitely many episodes are selected,
   which depends on his proposals (item 187).
3. The one-off bound on infinite records and for a countable class in Lean; a computable
   certified potential and charge where the reference policy carries risk; N3a and N3b
   (item 190).
4. N4 as stated, over a declared class of causal environments and for a rule that reads his
   market; T4 (item 196).
5. An inductor usefulness result in one natural family (item 189). Forecasts for plans he does
   not propose are held to nothing and still enter his choice (items 103, 188).
6. Category II: P1, T2, P4; and P3, disclosure against silence (items 188 and 189).
7. A delay that is not uniformly bounded; a rate.

## What would reopen

For the reading: a revision of the pinned library past the revision `READING.md` names, or a
correction to the paper's statements of Theorems 4.3.8, 4.5.10 or 4.8.16. For each registered
result: the `lean` job failing on its declaration after a change of the pin in
`lean/lakefile.toml`.
