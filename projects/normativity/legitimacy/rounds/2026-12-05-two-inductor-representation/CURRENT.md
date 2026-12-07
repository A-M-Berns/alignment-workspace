# The design theorem for logical inductors: where it stands (2026-12-07)

**Verdict of the round.**
T1-USEFULNESS-AND-P1-FOR-A-PRINCIPAL-WHO-IS-A-MARKET-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-NO-ONE-OFF-BOUND-WITHOUT-A-RESTRICTION
— conditional guarantees of different forms for an adviser whose forecasts come from a market,
stated for three protocols whose composition is not claimed, and conditional results for a
principal who is a market; not a single instantiated design theorem for a corrigible,
non-manipulative and useful adviser. Kernel-checked for a market that the test traders do not
exploit: the three inequalities of the design theorem for one inductor, under reference-stretch
testing with the restrained rule; a comparison of sampled scores for an adviser who explores his
own admissible plans, with two estimates and a test or with one estimate under the mixed rule;
for a principal who is herself a market reading his published prices, that she does at least as
well as what he published, the example of silence and the comparison of the two samples, for a
market of hers that her gated traders do not exploit, with a report-orthogonality condition on
the silent episodes, his accuracy on the publication episodes and the conditions on his
forecasts as hypotheses on sequences. Proved on paper and checked by no machine: that such
markets exist under admissible causal generation rules, for one record and for the coupled
pair, that the test traders are in the class they are built against, that the coin gives
balance and that the exploration draw gives the transfers. For a listed one-off event, under
the certified event gate, a bound with certified potentials is kernel-checked in a finite form,
and so are the general statement that with nothing assumed of the environment every departure
can be made catastrophic and a bound from a certified charge on his acts alone. Closed, each as
a declaration registered lean-proved, reopening if the lean job fails on it after a change of
the pin in lean/lakefile.toml: in lean/Workspace/Deference/Contrib/TwoInductor.lean,
Quest.Hyp.P1 (design.principal-inductor-no-worse-than-published): if her traders that stake on
a binary question the positive part of his published price less her price, in either
direction, do not exploit her market, then over the episodes at which he published the average
of her squared error less his plus the squared distance between the two prices has limsup at
most 0, with no assumption about the source of the published numbers and a witness whose first
price is wrong; Quest.Hyp.T2 (design.silence-necessity-quarter): where her gated traders with
the constant 1/2 and with his published price do not exploit her market, the
report-orthogonality condition holds on the silent episodes and his published prices are
accurate in mean square, her average squared error tends to 1/4 on the silent episodes and to 0
on the publication episodes; and Quest.Hyp.P4 (design.publication-gain-quarter): the same
comparison of two samples of one history, observed and not causal. Closed earlier and
unchanged: weighted_unbiased and MixedExplorer.useful of WeightedBet.lean
(called-off-bet.price-weighted-unbiased, design.inductor-usefulness-one-estimate), surg_lower
and cap_family of NoCoverageGeneral.lean (gate.no-coverage-surgery-bound,
gate.partial-coverage-bound), Explorer.useful and Limit.never_tried of InductorUseful.lean
(design.inductor-usefulness-on-samples, design.untried-communication-limit), cap_thr and
NoCoverage.forces_reference of CertifiedGate.lean (gate.certified-potential-bound,
gate.no-coverage-forces-reference), menu_unbiased and Learner.T1 of CalledOffLearner.lean
(called-off-bet.menu-unbiased-in-unit-interval, design.inductor-learner-three-inequalities) and
Bet.unbiased of CalledOffBet.lean (called-off-bet.unbiased-on-realised-occasions). Living
notes: RESULT.md, the assembled statement, rewritten after outside reviews 66 and 67 (three
protocols stated as three; the gap to the corrigibility framework, no legitimacy predicate being
defined; every hypothesis stated; one status per individual claim), which adds no result;
TWOINDUCTOR.md as corrected after outside review 66 (the coupled pair under admissible causal
generation rules; what her class must contain, membership being a separate lemma; that his
accuracy does not pass to a downward-rounded publication without a mesh condition; silence as an
aggregate obstruction; the forecast conditions with their orientations; the information
condition on silent occasions; self-reference); on paper, EXISTENCE.md, BALANCE.md and
ONEOFF.md; USEFULNESS.md and NOCOVERAGE.md as corrected after outside review 65, with the
sentences reviews 66 and 67 corrected. Open: one adviser running the three protocols together
(item 198); that forecasts by communication remain forecasts of the testing events the
calibration argument needs (item 199); each hypothesis on sequences of the example of silence
derived for the pair in one specification, the pair in Lean, a principal whose class of traders
is smaller than his, and that the gated traders are in her class (item 197); publication
against a reference plan that does not disclose (item 188); that the weighted test traders are
in the class of the existence proof, the mixed rule for a menu with a plan not admissible at
every episode, and usefulness of a communication other than the reference plan's (item 103,
item 189); an outside reading of the paper proofs and of RESULT.md and TWOINDUCTOR.md as they
stand, and the correspondence of the Lean structures' fields with the coupled run (item 91,
item 187); the one-off bound on infinite records and for a countable class in Lean, and who
supplies a computable certified charge (item 190); a question of minimality for the one-off
certificates once the admissible certificates are fixed, the two certificates with
certification error in Lean, and the causal form of the negative result in Lean (item 196).

`RESULT.md` is the results stated in one place: three protocols, the setting, every hypothesis,
each theorem with a reading in words and its status, the dependency map, what a designer must
supply and the limits, the gap to the corrigibility framework among them.
`VERIFICATION.md` is the register of the thirteen results of `CalledOffLearner.lean`,
`CertifiedGate.lean`, `InductorUseful.lean`, `WeightedBet.lean`, `NoCoverageGeneral.lean` and
`TwoInductor.lean`; `EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` are the proofs on paper;
`USEFULNESS.md` is the usefulness results in words, with their limits; `NOCOVERAGE.md` is the
one-off event with no coverage assumption; `TWOINDUCTOR.md` is the statements that assume the
principal is a market (category II), kept apart from the rest; the section below is the
register of the lemma in its smallest form.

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
reviews 62 and 63 read the three proofs on paper without the paper's wording or the library's
declarations; `REVIEWS.md` maps each of their findings to the section that answers it.
`USEFULNESS.md` marks each statement as Lean or paper; its Proposition 2, its Lemma T with the
three applications, the label construction, the sharper bound, its Propositions U1′ and V and
its hypotheses (PE), (D), (G) and (LB) are on paper; Proposition V is in outline.
`NOCOVERAGE.md` marks each statement likewise; the interface assumption, T1's conditions on the
modified record, the market argument, the two certificates with certification error and
Propositions C and R are on paper. Mathematical review 64 read `USEFULNESS.md` before its
§§4A to 4C existed, with a proposal for them; mathematical review 65 read those sections and
`NOCOVERAGE.md` as the sixth follow-up left them. The texts that answer review 65 are unread
outside. `TWOINDUCTOR.md` marks each statement as Lean or paper: Theorem C (coupled existence)
and the market-level form of the example of silence are on paper; the membership of the gated
traders is a separate lemma, not proved; what it says of the trust-between-inductors notes
rests on `READING.md` §6 and the notes were not read again. Mathematical review 66 read
`TWOINDUCTOR.md` as the seventh follow-up left it, and review 67 read `RESULT.md` as the eighth
left it; the texts that answer them, `RESULT.md` rewritten among them, are unread outside.

## What is open

1. An outside reading of `EXISTENCE.md` as repaired after review 63 (`REVIEWS.md`). What it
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
4. For the one-off event with no coverage assumption: the causal form of N4 and T1's
   conditions on the modified record in Lean; the two certificates with certification error
   in Lean; a question of minimality, which first needs the admissible certificates and their
   source fixed; the classes of environments that admit a bound, which are not characterised
   (item 196). Who supplies the charge (item 190).
5. Usefulness beyond `USEFULNESS.md`: that the weighted test traders are in the class of
   `EXISTENCE.md`; the mixed rule for a menu with a plan not admissible at every episode;
   the transfers, balance and densities from the draw in Lean; the hypothesis that the label
   is not seen, which a design must meet (items 103, 189). The cost of exploration does not
   vanish in the difference of running averages. Calibration on realised occasions imposes no
   requirement on forecasts for a communication he never tries (N1; item 188).
6. Category II beyond `TWOINDUCTOR.md`: the hypotheses on sequences of T2 and P4 derived for
   the pair in one specification that meets them jointly (report-orthogonality, his accuracy on
   the publication sample, the forecast conditions and balance; that his estimates separate
   the plans is not derived at all); the pair and Theorem C in Lean; a principal whose class of
   traders is smaller than his; that the gated traders are in her class; the domain of
   questions for which his published price can be accurate (item 197). P2 and P3, publication
   against a reference plan that does not disclose (items 188 and 189).
7. A delay that is not uniformly bounded; a rate.
8. One adviser running reference-stretch testing, the mixed rule and the event gate together:
   the composition theorem, with what each existing result gives up (item 198).
9. That forecasts identified by communication remain forecasts of the testing events the
   calibration argument needs (item 199).
10. The gap to the corrigibility framework: no legitimacy predicate is defined, the evaluation
    is a bounded recorded one, and the penalty above one does not give the framework's strict
    priority (`RESULT.md` §1; `DECISIONS.md`, *Awaiting the author*).

## What would reopen

For the reading: a revision of the pinned library past the revision `READING.md` names, or a
correction to the paper's statements of Theorems 4.3.8, 4.5.10 or 4.8.16. For each registered
result: the `lean` job failing on its declaration after a change of the pin in
`lean/lakefile.toml`.
