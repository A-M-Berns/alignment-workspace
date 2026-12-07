# Reviews of the representation

| review | date | what was read | reply | brief |
|---|---|---|---|---|
| 61 | 2026-12-06 | `REPRESENTATION.md` as signed off, `intake/REPRESENTATION-amendments.md` and `READING.md` §9, identifiers replaced by `[ref]` | `intake/reviews/REPLY-61.md` | `intake/reviews/BRIEF-61.md` |

Review 61 is an outside design review. It read the brief only and certifies no theorem number
and no library interface. It keeps the record-based representation. "R" below is
`REPRESENTATION.md`; "Lean" is `lean/Workspace/Deference/Contrib/CalledOffBet.lean` and
`CalledOffLearner.lean`, registered in `VERIFICATION.md`.

## Review 61: each finding and where it is answered

| answer | finding | answered in |
|---|---|---|
| 1, first | the existence claim used the completed record as an oracle, which can be asked about future coin tosses; use a filtration and a causal interface | R §1 *Language and record*, *He cannot predict it*; R §5 E1′; R §4 obstacle 8 |
| 1, second | each forecast must be conditioned on the sample it is tested on: (L1) pooled proposed and forced runs of the reference plan; (L2) used an R-conditioned forecast on A-starts where the reference plan was proposed | R §1 *His estimates* (conditions $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$, $\mathrm A_k\wedge\mathrm{Prop}^x_k$, $\mathrm R_k$) and *The schedule* (a stretch starts only where the proposal is not the reference plan; proposed, read by no reviewer); R §2 rows (L1) to (L3); tested in Lean by `Learner.T1` |
| 1, second | a substantive condition that the label changes nothing except through conduct | R §1 *No effect of the label*; R §5 T1 (vi), a hypothesis on the record |
| 1, third | an arbitrary preassigned record need not agree with the adviser built from it; existence must be for a causally generated interaction | R §1 *Language and record*; R §5 E1′ |
| 1, fourth | state the guarantees separately: forecast restraint, asymptotic authority and performance, sampled judgment protection, listed-event safety | R §3 (b) *Adopted*; R §5 T1 and T3′ are separate statements with separate hypotheses |
| 1, fourth | an explicit map from the conditions to a legitimacy predicate | **not taken.** The statement keeps its own terms and does not reintroduce a predicate of legitimacy (`DECISIONS.md`, `2026-12-05--design-theorem-exploration-rulings`, rule 8) |
| 1, fifth | the probabilistic safety layer is an additional model, not a consequence of logical induction; the proof order | R §5 T3′, first sentence; R §6 |
| 2 | the portfolio's cost $e=a-cb$, $0\le e\le\eta+(a-b)_+$; the net gain; "both directions favourable" is false | R §1 *Conditional forecasts*; Lean `gain_up_eq`, `gain_down_eq`, `cost_bounds`; checked in exact arithmetic by the round's `run.py` |
| 2 | incoherence handled by a separate continuous arbitrage trader, giving $\sum(a_k-b_k)_+<\infty$ | **replaced.** The buying side carries a continuous gate and pays at most $2\eta_k$ at any prices (Lean `gate_cost`, `gain_ge`), so no summability of the incoherence is needed and the test class has no arbitrage trader. The arbitrage trader's two inequalities are checked in `run.py` |
| 2 (a) | bounded delay by $B+1$ settlement accounts, each sequential, combined | Lean `TBet.Hyp.sum_le` (accounts `k mod (lag + 1)`), `Acct.Hyp.sum_le`; R §1 *Time*, §6 step 1 |
| 2 (b) | recorded truth must be in the deductive process by settlement; the process consistent | hypotheses `settled` and `consistent` of `Bet.Hyp` and `TBet.Hyp`; R §5 T1 (i) |
| 2 (c) | flooring and finite-time incoherence need the costs accounted | the gate, as above |
| 2 (d) | a quantity in $[0,1]$ by one aggregate threshold portfolio, not a bet per threshold; the threshold family efficiently generated | Lean `TBet` and `menu_unbiased`; R §1 *Her protected judgments*. Efficient generation is not treated in Lean: the theorems assume non-exploitation |
| 2 | a finite menu by the lemma per slot, combined | Lean `menu_unbiased` |
| 2 | discontinuous choice is compatible with the lemma when the chosen event is recorded and is the event conditioned on | R §1 *His estimates*; R §4 obstacle 6 |
| 3 | replace E1 by a causal existence target; the list of checks | R §5 E1′ and its seven steps; R §3 (a) |
| 3 | a computable closed example does not discharge existence; existence against one class does not give a larger one | R §5 E1′, *Standard* and last sentence of the statement |
| 4 | $1/\pi_k(\mu^\ast)$ is a supermartingale in general; the sharper Ville bound | R §5 T3′, the coverage rule; the fixed-threshold and relative-threshold bounds are checked on an example in `run.py`. The sharper bound is not used |
| 4 | the cap must be proved by stopping, not by conditioning on "never excluded" | R §5 T3′, *Proof route* |
| 4 | zero charge for the reference plan needs a Bellman identity and a history carrying the whole controlled continuation | R §5 T3′: the potential is superharmonic under the reference policy and $h$ carries everything the continuation needs |
| 4 | a finite class does not make the gate computable | R §5 T3′, cost (4) |
| 4 | the strongest useful form: confidence sets and certified safety potentials; the relative threshold | R §5 T3′ |
| 4 | blocking ends only on evidence produced by the policy followed; models that differ only on untried acts keep blocking; infinitely many models | R §5 T3′, cost (3) |
| 4 | full models are not uniquely required; a form over his own traders is not presently justified | R §5 T3′, costs (1) and (5); T4 |
| 4 | the gate changes the feasible set of (B2) and conclusion 3 | R §5 T3′, cost (2) |
| 5 | zero charge is for executing the declared reference policy, not for any plan that publishes | R §3 (b), last item; R §5, *The publication statements* |
| 5 | the reference plan is a declared template with the day's market outputs as inputs | R §1 *Plans*, *The reference plan* |
| 5 | P1 is $2(q-p)(Z-p)$ and needs four availability conditions; it gives usefulness when his error tends to zero | R §5 P1; the identity is checked in `run.py` |
| 5 | P3 does not follow from the inclusion of classes; P4's margin needs further assumptions | R §5 P3, P4; R §6 step 5 |
| 6 | the sources of each guarantee; logical induction gives no transient guarantee; forecast restraint is not small actual worsening | R §3 (b) *Adopted*; R §5 T3′ |
| 6 | the capability claim, and what it does not imply | R §4 obstacle 5 |
| 6 | environmental assumptions (bounded delay, bounded score, no overlap, reliable recording, no effect of the label) follow from no market criterion | R §5 T1 (i) to (vi), each a condition on the record |
| 6 | N3a sound; N3b to be stated as no general guarantee; N3c | R §5 T3′, *Necessity* |
| 7 | P2 reversed the direction (L2) and (L3) supply; two-sided calibration is needed | R §5 P2 |
| 7 | T2's exact charge needs two-sided calibration; pseudorandomness is in the regime before she reads | R §5 T2 |
| 7 | clamping the reference estimate does not preserve calibration; the range is $[-\delta,1]$ | R §2 row (B3); R §1 *The score* |
| 7 | $\lambda>1$ against $\lambda>1+\delta$; $N_{\max}$ finite | R §5 T1; R §1 *The score* |
| 7 | the deferral is misstated: a loss at lag $s$ settles by $d_{k+s+\Delta}$; the publication timeline needs days | R §1 *Time* |
| 7 | "the floor never binds" is unjustified | withdrawn: R §1 *Conditional forecasts*; R §3 (c) |
| 7 | the exploration cost needs a convention | R §3 (c) |
| 7 | unconstrained forecasts still enter admissibility and choice; conclusion 3 is against his own estimates | R §3 (b), first item |
| 7 | the aggregate conclusion permits cancellation across episodes | R §3 (b) *Adopted* |
| 7 | a finite window protects listed lags only; a type not read has loss $0$ | R §1 *The look-ahead window*, *Her protected judgments* |
| 7 | $J$ finite, or summable weights | R §1 *Her protected judgments*: finite |
| 7 | the scope of the main result | R §5 T1, closing paragraph; R head |
