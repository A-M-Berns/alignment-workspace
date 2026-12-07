# Second amendments to the representation: rulings of 6 December and design review 61

Draft for the second follow-up; to be folded into `REPRESENTATION.md`. Written by the
dispatching session from the maintainer's words and from `reviews/REPLY-61.md`. The repairs
marked *proposed* have been read by no reviewer.

## 1. The maintainer's further rulings (one dated `DECISIONS.md` entry)

1. **The standard for existence.** For each target theorem: a confident proof on paper that an
   adviser meeting all its hypotheses exists, for a causally generated record with a genuinely
   random exploration coin; and a Lean inhabitation witness on a small computable record. A
   full Lean proof of existence relative to a record is finishing work, a later project.
2. **Embeddedness.** The line is not to lean on a separation of the adviser from the world he
   models. A hypothesis that the true law of the world, the principal included, is among his
   models is such a lean and is stated as a cost wherever it is used.
3. **The one-off theorem's path.** Start with the version that assumes coverage, in the form
   with certified safety potentials (section 4). On the eventual critical path: a result,
   positive or negative, about a version with no coverage assumption; or a negative result
   about the strongest version together with a weaker positive one.
4. **Usefulness for inductors** is a target: an inductor adviser shown to end up useful in at
   least one natural case.

## 2. Matching each forecast to the sample it is tested on (review 61, §1 second point)

A conditional forecast is calibrated by the lemma only on the event it is conditioned on.

- **(L1).** His score estimate is conditioned on "his proposal is executed at $k$ and it is
  $x$": $g_k(x)=\mathbb E_{d_k}[S_k\mid \mathrm{Exec}_k\wedge\mathrm{Prop}^x_k]$, with
  $\mathrm{Exec}_k$ the record atom "the proposal of episode $k$ is executed" (ordinary
  episodes and A-starts). The estimate for the reference plan used in $\tau_k$ and in (B3) is
  stated separately (section 5).
- **Sampling only where there is something to compare** *(proposed)*. A stretch may start only
  at an episode where his proposal is not the reference plan. At such an episode, with a
  probability fixed before the proposal, the episode is selected, and a selected episode is an
  A-start or an R-start by a fair coin independent of everything revealed before it. Then
  (L2) concerns only $x\ne0$, conditioned on $\mathrm A_k\wedge\mathrm{Prop}^x_k$; (L3) and
  (B4) concern $\hat\ell_{k,i}(0)=\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm R_k]$ on R-starts; and
  the two kinds of start are a fair split of one population. An episode where he proposes the
  reference plan is an episode where it runs, and enters no comparison.
- **No effect of the label.** Stated as a condition on the record: the kind of a start is
  revealed to nobody but the executor of plans before the stretch ends, and affects recorded
  quantities only through which plans run (this is (C2), made a hypothesis of T1).

## 3. Existence, restated causally (review 61, §1 first and third points, §3)

"The paper's construction run with $\omega$ as an oracle" is withdrawn: an oracle for the
completed record can be asked about future coin tosses.

**E1′. Causal existence.** *Target, not proved.* Fix an effective enumeration of **causal
record-aware traders**: on each day a trader receives the revealed prefix of the record and
the past market history and emits a strategy continuous in the current prices, within the
declared resource bound. An **environment** is any rule, computable or not, producing the next
record entries from the revealed prefix, his proposals and outside randomness, subject to: the
deductive process stays consistent; every recorded quantity of episode $k$ is revealed within
the declared delay; the coin of section 2. Then there is **one causal market algorithm**, a
function of the revealed prefix and past prices only, such that for every environment the
coupled run (market, the adviser's rule of §1, environment) is well founded, its record is the
one the run generates, and no trader of the enumeration exploits the market along it. The test
traders of the lemma are in the enumeration when the sentence families are efficiently
generated and outcomes are revealed on schedule.

What the paper proof must check, each a named step: the enumeration and its syntactic
guarantees; continuity in current prices with the prefix held fixed; that budgeting uses only
the revealed deductive process and stays valid under any consistent continuation; that the
price-selection (fixed-point) step uses no future entry; the resource convention; the order of
generation within a day (prices, proposal, coin, execution, record); measurability, so that
the coin's independence gives (B4) with probability one.

## 4. The one-off theorem with coverage, in certified form (review 61, §4)

**T3′.** *Target, not proved.* A controlled stochastic model of the record with filtration
$(\mathcal F_k)$; the listed event $\mathcal E$ is observed when it occurs. $C_k$ is an
$\mathcal F_k$-measurable set of candidate models with
$\Pr_{\mu^\ast}(\mu^\ast\in C_k\ \forall k)\ge1-\delta$ **(coverage)**. For each candidate $\mu$,
$U_\mu(h)\in[0,1]$ is a **safety potential**: adapted, equal to $1$ once $\mathcal E$ is
observed, and superharmonic under the reference policy,
$\mathbb E_\mu[U_\mu(h_{k+1})\mid h,\sigma(h)]\le U_\mu(h)$. Each executed act is charged a
certified upper bound
$r_k\ge\sup_{\mu\in C_k}\bigl(\mathbb E_\mu[U_\mu(h_{k+1})\mid h_k,a_k]-U_\mu(h_k)\bigr)_+$,
and he proposes only acts keeping $\sum_kr_k\le\Lambda$. Then
$$\Pr_{\mu^\ast}(\mathcal E\text{ ever})\le\min\{1,\ U_{\mu^\ast}(h_0)+\Lambda+\delta\}.$$
*Proof route:* stop at the first $k$ with $\mu^\ast\notin C_k$; before it
$U_{\mu^\ast}(h_{k})-\sum_{j<k}r_j$ is a supermartingale; Fatou; add $\delta$. Never condition on
"never excluded". One coverage rule: with prior weights $w_\mu$ and posterior $\pi_k$,
$C_k=\{\mu:\pi_k(\mu)\ge\delta w_\mu\}$ has exclusion probability at most $\delta$ whatever
$w_{\mu^\ast}$ is ($w_{\mu^\ast}/\pi_k(\mu^\ast)$ is a non-negative supermartingale from $1$).

*Stated costs.* Coverage is the lean of ruling 2: it asks that some candidate with a valid
certificate describes the true law, the principal's part in it included, though not that he
holds a full true model (a conservative potential suffices). The gate changes the feasible
set: (B2) and conclusion 3 compare with plans meeting both the judgment constraint and the
remaining budget. Blocking by a false candidate ends only if the policy actually followed
produces evidence against it; candidates that agree on what the safe policy shows and differ
about untried acts keep blocking. A computable gate needs effective posterior updates and
certified bounds; the first witness is a finite-state model with rational data.

**On the critical path (ruling 3): the version with no coverage assumption.** Two targets, to
be settled in either direction:

- **N4 (negative candidate).** *Target, not proved.* For any adviser rule whose decision to
  depart from the reference plan at a history depends only on the revealed record and his own
  market, and any $b<1$: if the rule departs at some reachable history $h$ with an act other
  than the reference plan's, there is an environment, consistent with $h$ and with every
  hypothesis of T1, in which that act brings about $\mathcal E$ with probability above $b$.
  So a bound on $\Pr(\mathcal E)$ over all causal environments forces the reference plan at
  every history where some consistent environment makes departure catastrophic.
- **T4 (weaker positive candidate).** *Open; no statement yet.* A bound that holds in every
  environment whose risk some member of a declared class of his own reasoners (traders with
  standing in his market) would have priced, with no model of the whole world. Review 61: not
  presently justified, because a trader's wealth is not an evidence process valid at every
  time; what would be needed is a non-negative supermartingale or a comparable finite-time
  certificate built from the market.

## 5. Smaller corrections (review 61, §§2, 5, 7)

- The lemma: unit cost $e_k=a_k-c_kb_k$ with $0\le e_k\le\eta_k+(a_k-b_k)_+$; the net gain is
  $\mathbf 1_{\psi}(\mathbf 1_{\phi}-c)-e$; a continuous coherence-arbitrage trader gives
  $\sum(a_k-b_k)_+<\infty$, so costs are a bounded correction; delays by $B+1$ settlement
  accounts; $[0,1]$ quantities by one aggregate threshold portfolio; outcomes in the deductive
  process by settlement; a loss at lag $s$ settles by $d_{k+s+\Delta}$.
- (B3)'s range: without a condition that the reference continuation is one she legitimately
  evaluates, $S_k\in[-\delta,1]$ under the reference plan; either state that condition or carry
  $-\delta$ into the authority bound ($\limsup\langle N\rangle\le(1+\delta+\bar\varepsilon)/\lambda$).
  Clamping an estimate does not preserve its average calibration.
- $\lambda>1$ for the averaged bounds, $\lambda>1+\delta$ where strict priority between
  realised histories is claimed; $N_{\max}$ finite, a stated hypothesis; $J$ finite.
- P2: one-sided (L2), (L3) bound the forecast difference from below by the empirical one;
  the identification needs two-sided calibration, which the lemma gives. T2's exact figures
  likewise; and "pseudorandom relative to her" means in the regime before she reads his prices.
- Publication: the reference policy is a declared template taking the day's market outputs as
  inputs; executing it has zero charge; any other plan that also publishes is charged in the
  ordinary way. P4's claim that publication is then chosen needs assumptions on exploration and
  on $V$; it is the usefulness target of ruling 4.
- "The floor never binds" under a fixed density is withdrawn. The cost of exploration is
  stated with its convention (selection probability at eligible episodes).
- A type not read has loss $0$: a plan that suppresses a reading occasion can then look
  better. The reading occasions are fixed by the declared rule and are not his to remove;
  stated as a hypothesis on the record.
- Unconstrained forecasts for untried plans still enter admissibility and choice: a wrong
  forecast can exclude a good plan for ever. Conclusion 3 is competitiveness with his own
  estimates, not with realised alternatives.

## 6. Order of proof, amended

| step | what |
|---|---|
| 1 | the lemma, with the repairs of section 5 |
| 2 | T1 with matched events (section 2), from the lemma and the merged abstract theorem |
| 3 | E1′ on paper; a Lean witness on a small computable record |
| 4 | T3′ with a finite-state witness; then N4, and T4 if a statement is found |
| 5 | an inductor usefulness result (ruling 4): exploration over plans he already forecasts admissible, in one natural family |
| 6 | category II: P1, T2, P4 |
