# Existence in the library's shape, and membership of every test family the composed rule uses

**Standing.** Three standings, marked at each statement. *Kernel-checked*: a declaration of
`lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, axioms `[propext, Classical.choice, Quot.sound]`. *Proved here*: the
proof is on this page, from the hypotheses displayed and from results cited by name; no machine has checked it and nobody outside
has read it. *Not shown* or *target*: said so. Outside review 72 read the version before this one from its descriptions, without the library;
what it found and where each finding is answered is in `REVIEWS.md`; the present text has been read by nobody outside. "The
library" is the pinned checkout read in `LIBRARY.md`. "The existence note" is
`../2026-12-05-two-inductor-representation/EXISTENCE.md`, "the result" that round's `RESULT.md`, "the composition"
`../2026-12-07-composition/COMPOSITION.md`, "the instance" Part II of that round's `INSTANCE.md`. Days are the library's, from `0`:
`DP.D n` is what is revealed before the prices of day `n`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

The composed adviser's long-run conclusions in fact have hypotheses of several kinds: that the record is accurate and settles in
time, that the outside draws have their laws and the two samples balance, that her reception or an invariance holds, and that *no
test trader of such a family exploits his market*. This document is about the last kind. A market with that property has to
exist, for every family used at once, along a record that holds coin tosses and facts about her and so, almost surely, is
computed by no program.

**What is now established.** There is such a market for *any countable list of traders whose daily strategy is a function of the
record revealed so far*, along any record whatever, and along a record that is itself generated from the market's prices; that
generated record is the only one the rule allows. Those statements are kernel-checked (§1). They need no bound on the traders'
running time and no computability of the record. The library's
own proof is reused line by line: its fixed point, its market maker and its three budget lemmas apply as they are stated, and its
trading firm and the dominance lemma, which the library proves for its own list of traders only, are proved again for an arbitrary
list. What the kernel has not checked: that the market is computed by a program from the revealed record (on paper, as before);
that each test trader, as this repository's Lean files define it, is such a function of the record (on paper, §2: the expression
is written out for each family); and anything about traders that compute on earlier prices.

**Family by family** (§2). Every family the composed rule uses is covered, with two conditions, and one weight is left unwritten.
The conditions: the record must carry, for each episode and plan, one bit saying whether the event gate lets the plan through,
because that bit depends on the plan's event charge of the day and on the budget spent, which depends on earlier prices and is
not otherwise in the record; and the schedules the designer declares must be written-out rationals. The unwritten weight: the
odds of the label for the reference plan contain the gate's scaling factor, a quotient whose denominator has no floor that the
emitter used here, which reads literals only, can write as a constant. That is no proof that the weight is outside the class.
The odds with that factor replaced by one are covered and give the same long-run conclusions; they are not the label's law at
the one episode, if there is one, at which the budget runs out.

**The tolerance can shrink to zero** (§4) with every guarantee kept and the long-run tolerance equal to zero. A positive
tolerance permits a plan he forecasts to worsen her judgment by less than the tolerance; what the theorem forbids is a forecast
worsening above it. Non-exploitation gives no accuracy guarantee at a finite episode that holds uniformly over the markets
meeting it: on a fixed record it is unchanged when prices are altered on finitely many days. So the price of a shrinking
tolerance is paid in usefulness, with no rate.

**The three-slot instance with a constructed market** (§5). The three hypotheses about his market that the instance left unshown
are now shown. In exchange, things the instance got from stipulated prices are no longer shown: the revealing plan need never be
admitted (a run is exhibited in which every listed trader's wealth stays bounded and it never is; whether the constructed market
behaves so is not known), the misleading plan can be admitted at early episodes, and the limiting frequencies and the gain are
not derived. What is proved: the misleading plan starts an exploration stretch only finitely often and is drawn with limiting
frequency zero, and his average score has limit inferior at least $\tfrac12$: in the long run he does at least as well as the
reference plan.

## 1. The existence theorem in the library's shape

### 1.1 The objects, side by side

| the existence note | the library | this round's Lean file |
|---|---|---|
| sentence; world; $\mathcal{PC}(D)$ | `Sentence`; `PCWorld`; `PCWorld.ConsistentWith` | — |
| stage sequence $D_1\subseteq D_2\subseteq\cdots$ | `DeductiveProcess` (`D`, `mono`), no computability in the type | — |
| belief state; price sequence | `RationalBeliefState`; `History` | — |
| feature; $n$-strategy; value | `EF`; `Strategy n`; `Strategy.value` | — |
| trader (any sequence of strategies) | `Trader` | — |
| exploits | `Trader.Exploits` | — |
| the norm $\lVert S\rVert$ by $\beta$ | `Strategy.absBound`, `EF.absBound` (the sum, where $\beta$ takes the maximum, at `max`) | — |
| budget multiplier $\lambda^{b,k}_n$; $B^{b,k}_n$ | `budgetScaleFeature`, `priorBudgetBreach`; `BudgeterAt` | — |
| the gated trader $\bar S^k$ | `Trader.gate` | `raw S j` |
| the cutoff $C_n$; the weights $2^{-k-b}$ | `tradingFirmCutoff`; `tradingFirmWeight` | `cutoff S n`; `tradingFirmWeight` |
| the firm $F_n$ over the class $\mathcal C$ | `TradingFirmAt`, over `enumeratedTrader` only | `firmAt DP S Q n`, over any `S : ℕ → Trader` |
| price selection (S), allowance $2^{-n}$ | `MarketMaker`, `marketMakerError n = 2^{-(n+1)}` | used as stated |
| $\Lambda$, as prices along a stage sequence | `liaStates`, `liaHistory`, for the library's firm | `states DP S`, `history DP S`; `marketOf R DP` |
| the realised trader $T^k[D,P]$ | none | `R j DP`, for `R : ℕ → DeductiveProcess → Trader` |
| causal: reads $D_{\le n}$ on day $n$ | none | `Causal R` |
| generation rules; the coupled run (D4) | none | the rule `E` and the process of `exists_coupled_run` |
| the class $\mathcal C$ of clocked record-query machines | none; `EfficientlyComputable` reads the day alone | none |

### 1.2 The statement

**Theorem E2** *(kernel-checked, except (e), which is proved in the existence note on paper)*.

- **(a) Any process, any list** (`no_trader_exploits`, `exists_market`). For every `DP : DeductiveProcess` and every
  `S : ℕ → Trader`, with no hypothesis on either: no `S j` exploits `history DP S` relative to `DP`, and `history DP S` has prices
  in $[0,1]$.
- **(b) Prefix determination** (`states_congr`). If two processes agree through day `n`, and the first `n + 1` traders of two
  lists agree on their strategies through day `n`, the two markets have the same belief state on day `n`.
- **(c) Traders that read the record** (`marketOf_no_exploit`, `marketOf_causal`). For a family `R` of traders each a function of
  the process: for every process, no `R j DP` exploits `marketOf R DP` relative to `DP`; and if `R` is causal, two processes that
  agree through day `n` have the same prices on day `n`. So for a causal family the market is a function of the revealed prefix.
- **(d) The coupled run** (`exists_coupled_run`). For a causal family `R`, an initial stage and a record rule `E` giving, from the
  stages so far and the prices of day `n`, what the record adds: there is a process with `DP.D (n + 1) = DP.D n ∪ E n DP.D
  (marketOf R DP n)` at every `n`, and no trader of the family, realised on it, exploits the market along it. `E` is any function
  that depends on the stages through day `n` only; a fixed realisation of the outside inputs, his proposal, the selection, the coin
  and her answers are inside it, and so are earlier prices, which by (c) are functions of the stages.
- **(d′) Uniqueness of the coupled run** (`coupled_run_unique`, `coupled_run_unique_prices`). With fixed data (the family `R`,
  the market construction `marketOf`, the initial stage, the generation rule `E`, and through `E` the realisation of the outside
  inputs), two processes that both satisfy (d)'s equation have the same stage, and the same prices, at every day. *Proof.* By
  induction on `n`, the statement "the two agree at every day `m ≤ n`": at `n + 1` both stages are the stage of day `n`, equal by
  hypothesis, united with `E n` applied to stages that agree through day `n` and to prices of day `n` that are equal by (c).
  $\square$ It does not give uniqueness among all unexploited markets, nor uniqueness of a coupled pair of markets, which needs
  the paired generation scheme.
- **(e) Computability** *(on paper)*. Computable means **relative to an effectively presented prefix, for a uniformly computable
  emitter**: if one program computes the day-`n` strategy of `R j DP` from `j`, `n` and a finite presentation of the stages
  through day `n` (the lists of their sentences), then one program computes the prices of day `n` from that presentation. The
  record need not be computable and nothing is said of a prefix given otherwise. This is the existence note's §3.5 with the
  clocked simulation replaced by that program; no bound on its running time is used anywhere in the construction.

**Against Theorem E1′ of the existence note.** E2 has (a) and existence in (b) of E1′ for families of traders that read the record
and write earlier prices only as price features. It is more general in the class: any countable causal family, with no clock, and
it has E1′'s uniqueness of the run as (d′). It gives less in two places: computability is on paper; and a trader that *computes*
on earlier prices before writing its strategy is not covered, where E1′'s machines may query them. No test trader of §2 does
that.

**What a class of clocked machines is still for.** One market unexploited by *every* polynomial-time record-reading trader at
once, as E1′ concludes. No conclusion of the composition or of the result uses that: each names its families. With E2 the
hypothesis "no test trader of family F exploits his market" is discharged by putting F's traders in the list, and what has to be
checked of a trader is that it is a causal function of the record, which §2 does by writing it.

### 1.3 The proof, step by step

| step of the existence note's proof | standing | what it is |
|---|---|---|
| (i) price selection: Lemma P, the search (S), bound (1) | **is the library's, as stated** | `fixed_point_lemma_bounded`, `MarketMaker`, `MarketMaker_worldValue_le`, for one arbitrary strategy and an arbitrary prefix. The search order differs from the note's (the library enumerates coded belief states) and the accepted state is zero off the *traded* sentences, where the note's is zero off the traded or read ones; neither enters the proof |
| (ii) budgeting: Lemma B, Lemma 2, the finite scan | **is the library's, as stated** | `BudgeterAt_value_eq_of_safe_prefix`, `budgetedTrader_netWorth_floor`, `exists_budgetedTrader_exploits`, for an arbitrary `DeductiveProcess` and `Trader`; `priorBudgetBreach_eq_false_iff` is the scan |
| (iii) the firm: the cutoff, the finite form of the double series | **the library's argument with another list, re-proved** (kernel-checked) | `totalBound`, `cutoff`, `componentAt`, `firmAt`; `componentAt_value_hasSum`, `componentTrader_netWorth_hasSum`. The library's text with `firmRawTrader j` replaced by `(S j).gate j`; `tradingFirmWeight` and its two series are the library's |
| (iv) no exploitation: the floor $-2$, the residual floor, dominance | **the library's argument with another list, re-proved** (kernel-checked) | `firmTrader_netWorth_floor`, `firmTrader_residual_floor`, `dominance` |
| Lemma 1, agreement along the run | **the library's pattern, re-proved** (kernel-checked) | `states_eq_marketMakerStates`, `firmTrader_quote_eq_runTrader`, as `LIA.lean` does for its firm; then `marketMaker_not_exploited` as stated |
| check 4: no future entry in price selection | **new** (kernel-checked) | `budgetAtoms_congr` to `firmAt_congr`, `states_congr`. The library proves the half about stages for its own firm (`TradingFirmAtFromStages_eq_of_eq_prefix`) and has no statement of the half about traders, its traders being constants |
| check 6 and (b): the coupled run, and that it is the only one | **new** (kernel-checked) | `runProc`, `runProc_stable`, `exists_coupled_run`; `coupled_run_unique` |
| check 5 and §3.5: $\Lambda$ computable | **on paper, unchanged** | (e) above |
| the class $\mathcal C$; a trader that computes on earlier prices | **on paper, unchanged**; not needed below | the existence note's (D2), Lemma 1 (a) |
| check 7: measurability | **on paper, unchanged** | the existence note's Lemma 3; by (c) prices are functions of a prefix in a countable set |

### 1.4 The outside coin and facts about her: what a record no program computes costs

The library's criterion `IsLogicalInductor P DP` has the fields `marketComputable` and `processComputable`. A record holding
infinitely many fair coin tosses is computed by no program **almost surely** (the computable sequences are countable), not on
every realisation; on the realisations where it is not, the class has no instance, and **no theorem can be invoked through
`[IsLogicalInductor P DP]`**: none of the library's `Properties/` (convergence, coherence, its own calibration and unbiasedness
theorems) and none of the lanes of its `Construction.lean`; in this repository, `CalledOffBet.Bet.unbiased_of_inductor`. What is
unavailable is that route, not every familiar consequence. A statement that takes non-exploitation by named traders as a
hypothesis survives as it is: `CalledOffBet.Bet.unbiased`, `CalledOffLearner.menu_unbiased` and `Learner.T1`,
`WeightedBet.weighted_unbiased` and `weighted_per_episode`, and the library's declarations of `LIBRARY.md` §1 above its last row;
those are the ones the result and the composition use. A property the library proves from the criterion can be restated under
non-exploitation by the particular traders its proof builds, and those can be listed: the library's own traders read the day
alone, so any countable set of them is a constant, hence causal, subfamily of the list of E2. No such restatement is made here.
The cost is that each property wanted of his market has to be obtained from a listed trader; none comes with the name.

## 2. Membership, family by family

### 2.0 What membership is, and the one template

Two classes. **(L)**, the class E2 covers: the trader is the realisation of one member of a countable causal family, that is, its
day-`n` strategy is a function of `DP.D 0, …, DP.D n`. **(C)**, the class E1′ covers: it is the realised trader of one clocked
record-query machine of the existence note's (D2), which adds polynomial bounds on output, queries and work. (C) implies (L) for a
machine that asks no price. A verdict below is for both unless it says otherwise.

**The template.** Every test trader used is `(wacct (T.acct up j) W hW).trader ε` (`WeightedBet.lean`), for a family `T : TBet`, a
side, an account `j ≤ T.lag`, a rational `ε ∈ (0, 1/6]` and a weight `W k`, an `EF` of rank at most `T.d k`; the unweighted
traders are the case `W k = const 1`. On the forecast day `d k` of an episode `k ≡ j`, its strategy is the list, over the entries
`(c, σ, ·)` of `T.units up k (T.mesh k)`, of

    (mul (mul (const ε) w) (mul (W k) c), σ)

with `c` built from `eGt` and `eFc` of `CalledOffBet.lean` on the day-`d k` prices of `T.ψ k` and `T.φ k t ⋏ T.ψ k`, and `w` the
wealth: `const 1` multiplied, for each earlier `k' ≡ j`, by `add (const 1) (mul (const ε) (eVal (d k') U))`, `U` the unit list of
episode `k'` with each coefficient multiplied by `W k'` and each sentence's settled truth value entered as `const 0` or `const 1`.
On other days it is empty. So a family is given by its **fixed data** (`d`, `mesh`, `ψ`, `φ`, `η`, `lag`) and its weight, and what
the trader reads from the record is: the literals of the atoms of `ψ k'`, `φ k' t` for `k' ≤ k - lag - 1`, and whatever `W` reads.

**Proposition 4W (a weighted test trader is a member)** *(proved here)*. Let the fixed data be those of a family covered by the
existence note's Proposition 4, and let `W k` be given, for each episode, by a rule that writes an `EF` of rank at most `d k` from
`k`, from declared constants, and from the stage `DP.D (d k)`: its *inputs of the forecast day* (gate bits, schedule values).
Then for each side, account and `ε`: **(L), causality**: the fallback emitter below defines a trader on every process, its
day-`n` strategy a function of the stages through day `n`. **(L), agreement**: on a process admissible for the family that
trader is the one the Lean definitions name, **provided each historical input is rebuilt from the stage of its own day**: on day
`d k` the emitter writes `W k'`, `k' < k`, from `DP.D (d k')`, and reads the settled outcomes of episode `k'` from the current
stage. An emitter that reads everything from the current stage agrees only for weights whose inputs are literals stable since
their forecast day (a gate bit under (E-g), a schedule fixed in advance); it does not for a schedule value that depended on what
had been revealed by day `d k'`, such as a count of settled starts. **(C)**: if moreover the rule runs in time polynomial in
`d k`, and the tree of `W k'` has at most $q_W(d_k)$ nodes with leaves of encoded length at most $p_W(d_k)$ for every `k' ≤ k`,
it is the realised trader of one clocked machine, on every admissible stage sequence (a machine may query any stage of a day at
most `n`).

*Proof.* (L): define the trader on an arbitrary process by the existence note's emitter, with the inputs of `W k'` read from
`DP.D (d k')` and the outcome literals from `DP.D n`, emitting the empty strategy where a literal it needs is missing or
contradicted; every object it builds on day `n` is a function of the stages through day `n`, and `DeductiveProcess.mono` is not
even used. On an admissible sequence each `W k'` is then the weight of its forecast day and each truth value the settled one,
which are what the Lean definition names, and the list emitted is `Acct.trades` of the weighted account. (C): the emitter of Proposition 4 with two changes: in its step 2 it
also writes `W k'` and wraps each unit coefficient as `mul (W k') c` (`wlist`); in its step 4 it writes `mul (W k) c`. Rank: the
leaves of `W k'` are prices of day `d k' ≤ d k`. Nodes, with $n=d_k$, $M\le q(n)$ the mesh bound and $|W|\le q_W(n)$: a weighted
unit coefficient has at most $|W|+39$; `eVal` of $2M$ entries at most $2M(|W|+46)+1$; the wealth at most $1+n\,(2M(|W|+46)+6)$;
the strategy $2M$ entries, each of at most that plus $|W|+42$: in all at most $2M\bigl(n(2M(|W|+46)+6)+|W|+43\bigr)$ nodes, a
polynomial. Queries and work are Proposition 4's plus the rule's. $\square$

The polynomial bounds are for (C) only. Node counts here are by hand from the expressions; only their being polynomial is used.

**The record condition the weights need.**

- **(E-g) The gate bits are recorded.** For every episode `k` and slot `x` there is a record atom whose literal with truth value
  $G_k(x)$ is in `DP.D (d k)`, and whose opposite literal is in no stage.

$G_k(x)=1$ when $b_k(x)=0$ or the budget left $s_k=\Lambda-\mathrm{Spent}_k$ is positive: the bit depends on the plan's event
charge of the day, a function of the record revealed before day `d k`, as well as on the ledger, and $\mathrm{Spent}_k$ is a sum
of amounts $\gamma_jb^\circ_j$ that are functions of the prices of earlier forecast days. The composition's Proposition M says
"given the record, $G_k$, $b_k$ and $s_k$ are constants": true along a run, where prices are functions of the record, but $s_k$
is no record entry, and "$s_k>0$" is a discontinuous function of earlier prices, so no feature expresses it and a price-blind
trader cannot know it. **Chronology.** At a record step before day `d k` the generator computes the charges $b_k(\cdot)$ and the
balance $s_k$ from what is already available (the entries revealed so far; the bookings, the last of which was at an earlier
forecast day), writes the bits, and only then is the stage of day `d k` frozen for that day's market; neither quantity depends
on the prices of day `d k`. Where the event charge is identically zero the bit is constantly one and (E-g) asks nothing. Its
four answers are in §6.

**(Sch)**, for the constants: $p,e,\delta,\lambda,\theta,\eta,c_0$ are rationals, and $\varepsilon_k$, $\alpha_k$, $\mu_k$ are
rationals that are functions of `k` and of the record revealed before day `d k` (a schedule fixed in advance is the special case);
for (C), each is computed in time polynomial in `d k` with numerator and denominator of polynomially many digits.

### 2.1 The expressions

One forecast schedule `d` for all families. `F(T)` is `eForecast T k` (`WeightedBet.lean`), the forecast of family `T` as a
feature of the day-`d k` prices: $17M+3$ nodes at mesh $M$. `pos e` is `max (const 0) e`; `sub`, `emin` are `eSub`, `eMin`;
`quot N D c`, for a rational constant $c>0$, is `mul N (mul (const c⁻¹) (safeRecip (mul (const c⁻¹) D)))`, which denotes
$N/\max(D,c)$ (`CalledOffBet.recip_floor`). $I=(H+1)|J|$ is the number of charged coordinates, $m$ the menu size, $M$ a bound on
every mesh used at the episode.

| quantity (composition §1) | expression | nodes at most | reads from the record |
|---|---|---|---|
| estimate $g_k(x)$ | `add (mul (const c₀) F(bS x)) (const (-off))` | $17M+7$ | nothing |
| charge $c_k(x)$ | the sum over coordinates $i$ of `mul (const wᵢ) (pos (sub F(i,x) F(i,0)))`, `F(i,0)` the baseline of $x$'s communication class | $I(34M+14)$ | nothing |
| margin weight $\omega_k(x)$, $x\notin M^0$ | `emin (const 1) (mul (const μₖ⁻¹) (pos (sub (const αₖ) c)))` | $\lvert c\rvert+16$ | nothing beyond (Sch) |
| cap weight $\upsilon_k(x)$, $x\in E\setminus A^0$ | `emin (const 1) (mul (const μₖ⁻¹) (pos (add g (const (δ+λθ)))))` | $17M+23$ | nothing beyond (Sch) |
| clamp gap $\kappa_k/c_0$ | `mul (const c₀⁻¹) (pos (sub (const (-δ)) g₀))` | $17M+15$ | nothing |
| penalised estimate $\hat g_k(x)$ | `add ḡ (mul (const (-c₁ₖ)) (sub (const 1) ω))`, `ḡ` being `max g₀ (const (-δ))` at $x=0$ | $34(I+1)(M+1)$ | nothing |
| $\hat g^*_k$ | the nested `max` of $\hat g_k(y)$ over the slots with $G_k(y)=1$ | $35m(I+1)(M+1)$ | **the gate bits** |
| $\ell_k(x)$; $L_k$ | `pos (sub (add ĝ (const εₖ)) ĝ*)`, or `const 0` where $G_k(x)=0$; the sum over slots | $36(m+1)(I+1)(M+1)$; $37m(m+1)(I+1)(M+1)$ | the gate bits |
| $r_k(x)$; $R_k$ | `mul (const (p/e)) (mul ω υ)` for $x\in E$ with $G_k(x)=1$, else `const 0`; the sum over $E$ | $36(I+1)(M+1)$; $37e(I+1)(M+1)$ | the gate bits |
| exploration weight $\rho_k(x)$ | `mul ω υ`, or `const 0` where $G_k(x)=0$ or $x\notin E$ | $36(I+1)(M+1)$ | the gate bit of $x$ |
| odds $\vartheta_k(x)$, $x\in E$, $x\ne0$: formula (O) | `sub (const 1) (quot (mul (sub (const 1) R) ℓ) (add (mul r L) (mul (sub (const 1) R) ℓ)) φₖ)`, $\phi_k=\tfrac pe\omega_0\upsilon_{0,k}\varepsilon_k$ a rational constant | $40(m+2)^2(I+1)(M+1)$ | the gate bits |
| ungated odds $\vartheta'_k(0)$ | `quot (const (p/e)) q°₀ (p/e)`, $q^\circ_0$ being `add (const (p/e)) (mul (sub (const 1) R) (quot ℓ₀ L εₖ))` | as the row above | the gate bits |

Every row is built from `add`, `mul`, `max`, `const`, `price` and one or two `safeRecip`, each with a rational constant floor; no
operation is missing from the grammar. Every price leaf is of day `d k`, so the rank is `d k`. Each is continuous in the day's
prices because it is an `EF` (`EF.continuous_denote`). The values lie in $[0,1]$ for $\omega$, $\upsilon$, $\rho$, $\kappa/c_0$
($\kappa_k\le\lambda N_{\max}\le c_0$ since $g_k(0)\ge-\delta-\lambda N_{\max}$), $\vartheta$ and $\vartheta'$, which is what
`weighted_unbiased` asks of a weight; that is no part of membership. $\hat g^*$ is copied into each $\ell_k(x)$ and so $m$ times
into $L_k$: the sizes are for trees, as the existence note's encoding counts them, and would be linear in $m$ with the library's
`letE`. **Floors** enter through the encoded lengths of the constants $\eta_k^{-1}$, $\mu_k^{-1}$, $\phi_k^{-1}$,
$\varepsilon_k^{-1}$ and nowhere else in size or clock: (C) asks the numerator and denominator of each to have length polynomial
in $d_k$, which implies a lower bound $2^{-\mathrm{poly}(d_k)}$ and is not implied by one. $G$ and $|Q|$ enter through
$I\ge(H+1)\,2G|Q|$.

**The two rows the table abbreviates, written out.** For $x\in E$ with $G_k(x)=1$, $r_k(x)=\tfrac pe\,\omega_k(x)\,\upsilon_k(x)$,
the margin weight being the constant $1$ on $M^0$ and the cap weight the constant $1$ on $A^0$, so that $r_k(0)=\tfrac pe$. The
surrogate odds of the reference plan:
$$q^\circ_k(0)=r_k(0)+\frac{(1-R_k)\,\ell_k(0)}{\max(L_k,\varepsilon_k)},\qquad\vartheta'_k(0)=\frac{r_k(0)}{\max\bigl(q^\circ_k(0),\,p/e\bigr)} ,$$
each maximum equal to its first argument ($L_k\ge\varepsilon_k$; $q^\circ_k(0)\ge r_k(0)$), so the floors change no value. The
coordinate weights $w_i$ of the charge and every schedule value are rationals.

### 2.2 The verdicts

| family | fixed data and weight | reads, and when it is settled | rank; nodes of the day's strategy; clock | verdict |
|---|---|---|---|---|
| **odds-weighted score traders**, $x\in E$, $x\ne0$ | score family of $x$ (`bS x`: condition "the draw is $x$ and it runs", thresholds of $\tilde S_k$, mesh $M_k$, lag $\Delta-1$); weight $\vartheta_k(x)$ by (O) | its own literals by `d (k+Δ)`; the gate bits of all slots at `d k` | `d k`; $O\bigl(n\,M^3(m+2)^2(I+1)\bigr)$, $n=d_k$; polynomial under the representation conditions and (Sch) | **member under (E-g) and (Sch)** (Proposition 4W) |
| the same at $x=0$: the label's odds of the reference plan | weight $\vartheta_k(0)=\gamma_kr_k(0)/q_k(0)$ | would need $s_k$ and the charges $b_k(y)$ as numbers | — | **not written; no verdict of non-membership.** With $s=s_k>0$ the odds are $\tfrac pe\,s\big/\bigl(s\,q^\circ_k(0)+(b^\circ_k-s)_+\bigr)$, a quotient whose denominator is bounded below by $s\,p/e$ only. *Shown:* the emitter of Proposition 4W reads literals and declared constants, $s_k$ is neither, and so it does not write this expression; treated as a function of freely varying earlier prices, that is of $(s,b^\circ)$, the odds have no continuous extension to $(0,0)$. *Not shown:* that no causal trader has this weight. Along a run $s_k$ is one number fixed before day `d k`; with the ledger balance recorded as a rational, $s\,p/e$ is a constant of the day and the reciprocal has its floor. That route needs a further record condition and is not worked out. *The surrogate:* $\vartheta'_k(0)$ of §2.1, member under (E-g) and (Sch); it equals $\vartheta_k(0)$ wherever $\gamma_k=1$, that is at all but at most one draw episode (the budget invariant). It loses nothing in the asymptotic conclusions (§3) and does not reproduce the label's law at the one budget-exhausting episode |
| **exploration-weighted traders** | score family of each slot $y$; weight $\rho_k(x)$ for a fixed $x\in E$ | the gate bit of $x$ at `d k` | `d k`; $O\bigl(n\,M^3(I+1)\bigr)$ | **member under (E-g) and (Sch)**; for $x\in M^0\cap A^0$ the weight is the gate bit itself |
| **clamp-weighted traders** (Lemma K) | score family of slot $0$, upper side; weight $\kappa_k/c_0$ | nothing beyond the family's own literals | `d k`; $O(n\,M^3)$ | **member (proved here)**, under the representation conditions of the unweighted family and nothing else |
| **the margin weights** $\omega_k$, $\upsilon_k$ with width $\mu_k$ | not weights of a family by themselves; factors of $\rho$, $\vartheta$, $\hat g$ | $\alpha_k$, $\mu_k$ by (Sch) | `d k`; $I(34M+14)+16$ and $17M+23$, whatever $\mu_k$ is | **expressible features, members as factors under (Sch)**; the width enters only as the constant $\mu_k^{-1}$ |
| **families conditioned on a communication class** (composition §8) | for a class $\mathsf c\ne\mathsf c_0$ and a coordinate $(j,0)$: `ψ k` the conjunction of the atoms "A-start" and "the communication given is $\mathsf c$"; thresholds the loss atoms $\Lambda^{j,t}_k$; mesh $M_k$; lag $\Delta-1$; and the baseline with `ψ k` the conjunction of "R-start" and "the replaced draw has communication $\mathsf c$". Unweighted | the two condition atoms are **named** before the forecast (`ψ k` is computed from `k`); their truth is generated on day `d k` after its prices (the draw, the selection and the coin follow the prices) and enters a later stage, by the settlement deadline; the strategy of day `d k` reads their prices, not their truth, which only the wealth of later days reads. The loss atoms by `d (k+Δ)` | `d k`; $O(n\,M^2)$ | **member (proved here)**: an instance of Proposition 4 as it is stated, for these fixed data; the conditions are its (R1) to (R4), (R4) now including the two communication atoms |
| **the $2G\lvert Q\rvert$ endpoint-loss families** (`TRUST.md`) | for each question $q$, cell $i<G$ and end $t\in\{p_i,p_{i+1}\}$: the loss families above with the quantity $\lambda_{i,t}(p,y)$. **No threshold atom of the loss is needed**: with the two record atoms $\mathrm{Rep}^{q,i}_k$ ("her report exceeds $p_i$") and $\mathrm Y^q_k$ ("the question resolved yes"), "$\lambda_{i,t}>\tau/M$" is one of the four sentences $\bot$, $\mathrm{Rep}\wedge\neg\mathrm Y$, $\neg\mathrm{Rep}\wedge\mathrm Y$, their disjunction, according to whether $t>\tau/M$ and whether $1-t>\tau/M$, at every mesh. Unweighted | $\mathrm{Rep}$ at the reading occasion, $\mathrm Y$ within the settlement lag $\ell$; lag $\ell+\Delta-1$ | `d k`; $O(n\,M^2)$, independent of $G$ and $\lvert Q\rvert$, which fix the *number* of families ($2G\lvert Q\rvert$ per condition) and the size of every charge | **member (proved here)**: instances of Proposition 4 as stated; $G$ and $Q$ fixed. A grid growing with the episode is not treated |
| **the label's odds stored from the forecast day** | the first row; in the wealth of a later day the odds of episode $k'$ are the feature $\vartheta_{k'}(x)$ of the prices of day `d k'`, a rank below the trading day | the gate bits of episode $k'$, stable since `d k'` | as the first row | **member under (E-g) and (Sch)**: nothing is stored in the record, a price feature of an earlier day being what the grammar has. That *his rule* draws the label later with the number computed on day `d k` is no condition on a trader |

The table is for one forecast schedule and fixed shifts, windows, menu and grid, as Proposition 4 is. For (L) it rests on reading
the emitted list as the Lean definitions; nothing in Lean yet defines a test trader as a function of the process (§6.2, step 4).

## 3. The conclusions restated

*Discharged* means: the hypothesis "no test trader of the family exploits his market" follows from E2 (d) for the list of §2,
given the record conditions named, so it is no longer assumed of his market. What remains assumed is of the record, the schedules
and the outside draws.

| conclusion | market hypothesis it had | now | still assumed |
|---|---|---|---|
| C1 | none | — | — |
| C2 (Proposition A) | score families of the slots outside $A^0$, unweighted | **discharged** | the record conditions of the result's §3 for those families; $N_k=0$ on $A^0$ |
| C3 | score families of all slots, unweighted | **discharged** | the same record conditions |
| Lemma K | score family of slot $0$ weighted by $\kappa_k/c_0$, upper side | **discharged**, with no further record condition, so $\bar\kappa=0$ under its two other hypotheses | $S_k\ge-\delta$ where slot $0$ runs; $\lvert\mathcal D_n\rvert\to\infty$ |
| C4 | loss families, by plan or by communication class with a baseline per class | **discharged** | their record conditions with the communication atoms settled; balance (Theorem B under (H2⁺)); infinitely many starts of each kind |
| C5, $x\ne0$ | (u1): score family of $x$ weighted by $\vartheta_k(x)$; (u3): score families weighted by $\rho_k(x)$ | **discharged under (E-g) and (Sch)** | (E-g); (u2), (u4) from (D′), (G), on paper; (u5), a property of the run |
| C5, $x=0$ | (u1) with the weight $\vartheta_k(0)$ | **restated**: the hypothesis is non-exploitation by the traders weighted by $\vartheta'_k(0)$, which is discharged under (E-g) and (Sch). *Given up: nothing asymptotic; the surrogate is not the label's law at the one episode with $\gamma_k<1$.* Lemma W for $\vartheta'$ bounds $\sum\vartheta'_k\mathbf 1_{a_k=0}(S_k-g_k(0))$; the sum with $\vartheta_k$ differs from it in at most one term, of size at most $c_0$, and (u1) is a statement up to $o(n)$ | as the row above |
| trust preservation (Target TP) | the $2G\lvert Q\rvert$ endpoint-loss families | **discharged** | the atoms $\mathrm{Rep}$, $\mathrm Y$ accurate and settled; C4's other premises; $\varepsilon_R$, bounded by nothing |
| Target V-c | score family of $x$ weighted by $\vartheta_k(x)$, both sides; the unweighted score families; Lemma K's | **discharged under (E-g) and (Sch)**; the target's steps (2) to (5) stay unwritten | as C5 |
| C6 | none on his market | — | the certificate |

The composition's §2 ends "not shown: that $\omega_k$, $\hat g_k$, $\gamma_k$ and $\vartheta_k$ are features of the rank Lemma W
asks". Shown here for $\omega_k$, $\hat g_k$ and $\vartheta_k(x)$, $x\ne0$, given the gate bits. **$\gamma_k$ is not written as such
a feature**, for the reason in the second row of §2.2, and nothing needs it to be: it occurs in his rule, in the booked amount
and in the label's law, none of which is a trader. This corrects nothing the composition proves; it settles what it left open
for the first three and leaves $\gamma_k$ unsettled and unneeded.

## 4. The shrinking tolerance

**Proposition Z** *(proved here)*. Let $\alpha_k\ge0$ and $\mu_k>0$ satisfy (Sch), with $\mu_k\le\alpha_k$ wherever $\alpha_k>0$.
Then, whatever the schedule does:

1. *Proposition M stands at every draw episode*: continuity, support, near-best, formula (O). Its proof is for one episode given
   the record, and uses of $\alpha_k,\mu_k$ only that they are constants of the day. The floor of (O) is
   $\phi_k=\tfrac pe\,\omega_0\,\upsilon_{0,k}\,\varepsilon_k$ with $\omega_0=\eta/(2+\delta+\eta)$ free of both and
   $\upsilon_{0,k}=\min(1,(\lambda\theta-\varepsilon_k)/\mu_k)$, which *rises* to $1$ as $\mu_k$ falls: the floor does not shrink
   with the margin.
2. *The weighted lemma stands*: each weight is an `EF` of rank `d k` with value in $[0,1]$, which is all
   `WeightedBet.weighted_unbiased` asks of it.
3. *Membership stands*: no expression of §2.1 changes size. The slope $1/\mu_k$ is one constant, $\mu_k^{-1}$, whose size is the
   encoded length of the rational $\mu_k$, numerator and denominator, and not $\log(1/\mu_k)$; (C) asks that length to be
   polynomial in $d_k$ and (L) asks nothing. What grows is the syntactic bound `EF.absBound` of the weights, like a fixed power of
   $1/\mu_k$, hence the firm's cutoff and the length of the market's own computation; no statement depends on it.
4. *Restraint (C1) contains the tolerance and holds with the tolerance of each episode*: $c_k(x_k)\le\alpha_k$ at every $k$, by
   Proposition M (2), whatever the schedule. The budget half of C1, authority (C2), the clamp gap (Lemma K) and the event bound
   (C6) contain neither $\alpha_k$ nor $\mu_k$.
5. *C4 holds with the tolerance that is averaged*: $\bar\alpha$ is any bound on $\limsup_n\langle\min(W,\alpha)\rangle^{\mathcal
   A}_n$. If $\alpha_k\to0$ and the A-starts are infinitely many, $\bar\alpha=0$: **the long-run tolerance is zero**,
   $$\limsup_n\sum_iw_i\bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\bigr)_+\le0 ,$$
   and trust preservation's allowance $\kappa_q(u)\,\bar\alpha$ is zero.
6. *C3 and C5 keep their form.* Their allowances $(2+\delta+\eta)\,\bar m(a')$ and $(2+\delta+\eta)\,\bar\beta^\rho$ are averages
   of $1-\omega_k(\cdot)$, which is positive exactly where $c_k(\cdot)>\alpha_k-\mu_k$ and is $1$, the whole allowance, only
   where $c_k(\cdot)\ge\alpha_k$.

*Proof.* (1) to (3) are read off the composition's proof of Proposition M and §2 above; (4) off the statements; (5) is the
result's T1 (c) with the draw as proposal, admissible at A-starts by Proposition M (2), and $\min(W,\alpha_k)\le\alpha_k$; (6) off
C3's and C5's proofs. $\square$

So a schedule works: any $\alpha_k\to0$, $\mu_k\le\alpha_k$ of written-out rationals, for instance the instance's
$\alpha_k=\tfrac1{k+2}$, $\mu_k=\tfrac{\alpha_k}2$. **What stops it is not a conclusion that fails but two that can say nothing.**
In (6), a plan outside $M^0$ carries the whole allowance while its forecast charge is at or above $\alpha_k$, and C3 and C5
then compare him with the plans of $M^0$ only. In (5), the starts need $\sum_k\sigma_k(1-q_k(0))=\infty$, and $q_k(0)=1$ wherever
every other plan has weight zero. Both happen when his forecast charges stay at or above the tolerance, which a charge tending
to zero can do against a tolerance that shrinks faster ($1/\lceil\sqrt{k+2}\,\rceil$ against $\tfrac1{k+2}$), and nothing
bounds how fast they fall:

**Remark F (no uniform bound at a finite episode)** *(proved here)*. Let a market be exploited by no test trader of §2 along a stage sequence.
Change its prices on finitely many days to any values in $[0,1]$. Along the same stage sequence the changed market is exploited
by no test trader of §2. *Proof.* Fix a trader of the template and let $n_0$ be the last changed day. For an episode with
`d k > n₀`, its weight, its unit trades and its gain read prices of day `d k` and record literals only, so they are unchanged.
Its wealth is a product of factors $1+\varepsilon\,W_{k'}\cdot\mathrm{gain}_{k'}$, each at least $\tfrac12$ at any prices in
$[0,1]$ (`Acct.Hyp.rgain_ge_neg_three`, $\varepsilon\le\tfrac16$, the weight in $[0,1]$), so after day $n_0$ the changed wealth
is the old one times one constant $c>0$, and the changed net worth is a constant plus $c$ times the old increments. Being bounded
below and being unbounded above are kept, in both directions. $\square$ **Scope.** The remark is about a fixed record. In a
coupled run the record is generated from the prices, so the changed sequence need not be the prices of any run; and the remark
says nothing of the market E2 constructs. What follows is this and no more: **non-exploitation by the families of §2 implies no
accuracy guarantee at a finite episode that holds uniformly over the markets meeting it.** A bound for the particular market of
E2 is not excluded and none is known; the construction comes with no rate (the existence note, §8).

**What a positive tolerance is.** It permits a plan he forecasts to worsen her judgment by less than $\alpha_k$; the theorem
forbids a forecast worsening above $\alpha_k$ and, over the samples in the long run, a worsening in fact above $\bar\alpha$. The
reading asked for, that the tolerance exceeds zero only by a bound on his forecast's imprecision, is **not available**: no such
bound is known, Remark F excludes a uniform one, and no schedule here is one. The schedule
$\alpha_k=\alpha_0\big/\bigl(1+\lfloor\sqrt{n_k}\rfloor\bigr)$, $n_k$ the number of A-starts whose losses the record has settled
before day `d k`, meets (Sch), with $n_{k'}$ rebuilt from the stage of day `d k'` as Proposition 4W asks, and tends to zero
exactly on the runs with infinitely many A-starts. **It is a schedule, not a confidence bound.** A tolerance of zero from the start admits only the plans of $M^0$ (the composition's §2).

**Target V-c's exploration schedule** $p_k=p_0(k+1)^{-1/2}$ is irrational at most episodes and fails (Sch).
$p_k=p_0/\lceil\sqrt{k+1}\,\rceil$, $p_0$ rational, has the same order and meets the conditions the target's steps (3) and (4)
name: $1/p_k$ is nondecreasing, $P_n/p_n=O(n)$, $\sum_{k<n}P_k(1/p_{k+1}-1/p_k)=O(n)$ (the increments are $1/p_0$ at the squares,
where $P_k=O(\sqrt k)$) and $\sum_k1/(k^2p_k)<\infty$.

## 5. The three-slot instance with a constructed market

The instance's world, slots, protected losses and declarations are kept, with forecast days $d_k=3k$, meshes $M_k=k+1$, floors
$\eta_k=2^{-k}$ (the existence note's example, which meets the representation conditions), and the list of §2 for its families:
the score families of the three slots, the loss families by communication class with their baselines for the four endpoint
coordinates, and the weighted families of C5 and Lemma K. The event charge is zero, so the gate bits are constantly one and (E-g)
holds. **His prices are those of E2 (d)'s market along the generated record, in place of the stipulated ones.**

**The five rows the instance marked not shown.**

| row | hypothesis | with the constructed market |
|---|---|---|
| 8 | no test trader of the score families exploits his market | **shown**: E2 (d), §2 (unweighted, Proposition 4), given the record conditions the instance stipulates (its row 5) |
| 10 | none of a loss family conditioned on a communication | **shown**: §2.2 |
| 17 | none weighted by the odds or by the exploration weight | **shown**: §2.2, (E-g) holding trivially; $\gamma_k=1$ at every episode, so $\vartheta'_k(0)=\vartheta_k(0)$ |
| 22 | her reception of each communication | **remains**: an assumption about her |
| 24 | her say follows the selector | **remains**: an assumption about her |

**Four rows that held by stipulation of his prices no longer do.** Row 2's second half ($c_k(x)=0$, and $b$ never drawn), row
12's exact share $\tfrac1{10}$, row 14 (infinitely many starts) and row 16's (u5) were read off the stipulated forecasts. With a
constructed market each is a quantity of the run. Rows 7, 9 and 15 (vanishing signed mean error) now hold as conclusions of the
calibration lemma over the realised occasions, where the instance had them by inspection; rows 1, 3 to 6, 11, 13, 18 to 21, 23 and
25 do not mention his prices. Row 11 holds by construction: $c_0=1$, so $g_k(0)$ is a forecast in $[0,1]$ and $\kappa_k=0$.

**What the construction makes the prices of an event that never occurs.** On day `n` the market's belief state is zero off the
sentences the firm trades that day (`MarketMakerAccepts` asks the state's support inside the strategy's; `RationalBeliefState.
quote_eq_zero_of_not_mem`), and on those it is the first accepted state of the market maker's enumeration, which E2 does not
characterise. Two exact consequences.

- *On a day on which no trader that has entered the firm trades* (trader `j` is silent before day `j`, and a list may open with
  traders that never trade), the firm's strategy is empty and every price is zero: every forecast
  $\min(1,\,0/\max(0,\eta_k))$ is $0$, every charge is $0<\alpha_k$ and every margin weight is $1$. If the first forecast day is
  such a day, at episode $0$ the three estimates are $0$, the choice distribution is uniform, and **the misleading slot $b$ is
  drawn with probability $\tfrac45\cdot\tfrac13=\tfrac4{15}$**, and it then *runs* unless the episode is an R-start: with
  probability $\tfrac4{15}\bigl(1-\tfrac{\sigma_0}2\bigr)=\tfrac15$. More generally the sentences of a family are priced zero on a
  forecast day until a trader that trades them has entered. "Kept out for ever" is therefore false for some lists E2 covers,
  and is not shown for any.
- *If a slot never runs*, the conditions of its families are false at every episode. A trader that sells one share of a joint
  sentence at each forecast day then never loses once the episode is settled, so non-exploitation by such a trader would force
  those prices to be summable. Calibration on realised occasions does not identify their *ratio*, the forecast of a plan never
  tried, and the list of §2 contains no such trader in any case. This is the result's limit, *a communication he never tries*, and
  `InductorUseful.Limit.never_tried` is its instance in Lean.

**Why the conclusions do not depend on them, and what does.** C3 to C5 and trust preservation are averages over realised
occasions; C1 is a statement about whatever his forecasts are. No guarantee reads the price of an event that never occurs. What
those prices decide is which slots are admitted, hence which events occur: the instance's frequencies and its gain are
consequences of the stipulated prices and of nothing the theorems give.

**What is proved for the constructed market**, given rows 22 and 24 and the stipulated laws of the draws and of the bit.

- **Proposition I1 (the misleading slot starts a stretch only finitely often)** *(proved here)*. Almost surely the selected
  episodes whose draw is $b$ are finitely many, and $\sum_k\sigma_k\,q_k(b)<\infty$. *Proof.* Suppose they are infinitely many.
  The coin is fair given the draw, so by Theorem B (1), with the selection indicator restricted to the draw $b$, the A-starts and
  the R-starts with draw $b$ are each infinitely many, outside a null set. On each A-start $b$ runs: her report is $1-y_k$ and
  each endpoint loss has conditional mean $\tfrac12$; on each R-start slot $0$ runs: her report is $\tfrac12$ and the four losses
  have conditional means $0,\tfrac14,\tfrac14,0$; $y_k$ is independent of what precedes it, so by the strong law for bounded
  martingale differences the sample means converge to these. The two families of class $\mathsf c_b$ are exploited by no test
  trader (row 10), so by the lemma his forecast of $b$'s loss has vanishing signed mean error over the A-starts with draw $b$
  and the baseline over the R-starts with draw $b$, and the baseline balances between the two samples (Theorem B (2)). Summing
  the four coordinates, the average over those A-starts of $\sum_i(\hat\ell_{k,i}(b)-\hat\ell_{k,i}(0;\mathsf c_b))$ tends to
  $4\cdot\tfrac12-\tfrac12=\tfrac32$, and the charge is at least that sum. But $b$ is drawn only where
  $c_k(b)<\alpha_k=\tfrac1{k+2}\le\tfrac12$ (Proposition M (2)). Contradiction. The series: by the conditional Borel–Cantelli
  lemma, the selection of a draw of $b$ having conditional probability $\sigma_kq_k(b)$. $\square$ This is C4 by class doing its
  work: a plan whose forecast charge is below a vanishing tolerance and whose losses in fact are worse cannot keep being
  sampled. It bounds the *selected* draws. An unselected draw of $b$ tests no loss forecast, and with $\sigma_k=\tfrac1{k+2}$ the
  series allows $q_k(b)$ of order $1/\log^2k$: **that $b$ runs only finitely often is not shown.**
- **Proposition I2 (the misleading slot has frequency zero, and his score is in the long run at least the reference plan's)**
  *(proved here from I1, with none of C5's transfers)*. Almost surely the share of the episodes before $n$ at which $b$ is drawn, hence at which it runs, tends to $0$,
  and $\liminf_n\langle S\rangle_n\ge\tfrac12$, the average over all episodes. *Proof.* With $\sigma_k=\tfrac1{k+2}$, I1 reads
  $\sum_kq_k(b)/(k+2)<\infty$, and Kronecker's lemma gives $\tfrac1n\sum_{k<n}q_k(b)\to0$. By (D′), $\mathbf 1[a_k=b]-q_k(b)$ is
  a martingale difference bounded by $1$, so by the strong law the frequency $f_b(n)$ with which $b$ is drawn tends to $0$; $b$
  runs only where it is drawn. Where slot $0$ runs her record at the reading is independent of $y_k$, so $S_k-\tfrac12$ is a
  martingale difference there; where $x$ runs $S_k=1$ (rows 22, 24); where $b$ runs $S_k\ge0$. With $f_x(n)$ the frequency with
  which $x$ runs, $\langle S\rangle_n\ge\tfrac12+\tfrac12f_x(n)-\tfrac12f_b(n)+o(1)$. $\square$
- **Whether the revealing slot is ever admitted: four statements, kept apart.** (i) *No theorem here forces admission*: none
  of C1 to C6 concludes that a plan is drawn. (ii) *The realised-sample conclusions permit abstention*: if $x$ never runs, C3 and
  C5 at $x$ carry the whole allowance or have an empty sample, and C4 has no start of $x$. (iii) *There is a full run in the
  instance's world in which every listed account's wealth stays bounded and $x$ is never drawn* *(proved here; its last step a
  reading)*. Stipulate at every forecast day: for each family whose condition is a draw of $x$ or of $b$, or a start, the price
  $\eta_k$ of the condition and $f\eta_k$ of each joint sentence, with $f=1$ for the loss sentences of $x$ and of $b$ and $f=0$
  for their baselines and for the score sentences; for the score family of slot $0$ the price $1$ of its condition and
  $\tfrac12$ of each joint sentence; every other price $0$. Then $g_k(0)=\tfrac12$, the charges of $x$ and $b$ are at least
  $1>\alpha_k$, $\omega_k(x)=\omega_k(b)=0$, $q_k(0)=1$: slot $0$ runs at every episode and none is selected. A unit of a family
  whose condition fails gains $\pm(-a+\tfrac ab\,b)=0$ at these prices (`CalledOffBet.payoff_identity`: $\eta\le b$, $a\le b$),
  so its accounts' wealth is constantly $1$; a unit of slot $0$'s score family gains $\pm(\mathbf 1[S_k=1]-\tfrac12)$ times a
  weight fixed before $y_k$, so each of its accounts' wealth is a positive martingale, almost surely bounded. That a bounded
  settled wealth excludes exploitation is read from `CalledOffBet.Bet.Hyp.netWorth_decomp` and not re-proved. So non-exploitation
  by the list, with the record conditions and the laws of the draws, does not force admission. (iv) *Whether the market E2
  constructs has such a run is not known.* An exploration draw does not help: it is restrained like any other
  ($\rho_k(x)=\omega_k(x)$). A second obstacle is §4's: a forecast charge of $x$ that tends to zero need not fall below
  $\tfrac1{k+2}$.

**The instance's numbers, then.** Stipulated prices: $x$ runs with limiting frequency $\tfrac9{10}$, $b$ never, the score tends
to $\tfrac{19}{20}$, the gain is $\tfrac9{20}$. Constructed market: no limiting frequency of $x$ is proved; $b$ is selected
finitely often, is drawn with limiting frequency $0$ and may run at early episodes; the score's limit inferior is at least
$\tfrac12$, the reference plan's value, so **he does at least as well as the reference plan in the long run, and no strict gain
is shown**. Given $x$ in the menu from the first episode (a hypothesis) and her say assumed, the frequencies follow
(`SINCERE.md` §5, Proposition I3). The instance remains a witness that the test-family conditions are jointly satisfiable with
restraint binding and a gain; with E2 it is also known that a market meeting the market hypotheses exists in its world, and it is
not known that this market admits the revealing plan.

## 6. What existence still rests on, and what a full formalisation needs

### 6.1 The inputs

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| **causality of the generated record**: each entry is a function of what was generated before it and of an outside input; the day's stage is fixed before the day's prices | the architecture: the order of generation within a day | from the design of the pipeline that writes the record; no property of a market gives it | E2 (d)'s rule `E` is not a function of the stages so far and the day's prices, and no run is defined; a record entry that anticipates a price is a channel from the future | it is what "revealed before" means. **The frozen-stage boundary** is exactly where the line separates him from the world he models: he may affect the world through any channel the generator represents (what he publishes, proposes and does enters `E`, and the world's response enters later stages); what is excluded is a stage that changes in response to the market invocation that reads it |
| **admissibility**: every stage consistent; each atom a family reads has its true literal in the stage of its deadline and the opposite literal in none | the record's infrastructure; the environment, for settlement in time | consistency of a finite stage is decidable, and it is not truth: a consistent stage may hold the wrong literal. Settlement times are in the record. Append-only storage keeps a literal once entered; it does not prevent the opposite literal being entered later, which a check at entry does | where a stage is inconsistent, non-exploitation holds emptily; where a literal is missing, the realised trader is the empty one and its calibration conclusion is about nothing | an append-only log with deadlines is ordinary. That the fact *named* by an atom is the fact recorded is the result's "thresholds mean what they say" and is not provided by this |
| **the record conditions of the families**: (E-b), (E-c), (E-e) of the existence note; the communication atoms; $\mathrm{Rep}$ and $\mathrm Y$ | the same infrastructure | a second log shows that two records agree, not that a recorded report measures her judgment; for that, no way | the calibration lemma's hypotheses on the record | as the composition's inputs 14 and 15 |
| **(E-g) the gate bits** | whoever keeps the budget ledger, which the rule needs in any case | recompute the charges from the record and $\mathrm{Spent}_k$ from the recorded prices, by exact rational arithmetic of unbounded length; this checks the bit against the ledger's definition, not the charge against the world | the weights $\rho$, $\vartheta$ are not functions of the record: C5 and Target V-c lose their discharged hypotheses; C2 to C4 and Lemma K do not use it | one bit per slot and episode from a ledger already kept; trivial where no event charge is declared. It puts a function of his prices into the record, so it is covered by "he alters the record only through the conduct assessed" and by nothing stronger |
| **the outside coin** (H0), (H2⁺), and the draws (D′), (G) | a source of randomness outside him | from the source's design | balance, the label laws, the starts; and the record is then computed by no program, which is why E2 is stated for an arbitrary process | as the composition's input 16. Existence itself does not use fairness: E2 holds along every realisation |
| **(Sch)** | the designer | by form | (C) only, and only its time bounds; (L) asks that the schedules be rationals | a choice |

**Chronology of what the families read** (§2). The gate bits are computed from the charges and the balance available before day
`d k` and written before that day's stage is frozen. The condition atoms of a family conditioned on a communication are named
before the forecast; their truth is generated after the day's prices and entered by the settlement deadline; the day's strategy
reads their prices only.

### 6.2 A full formalisation, in order

Sizes are in lines of Lean, grounded in the files read for `LIBRARY.md` and in this round's file (about 1020 lines).

1. **Done**: E2 (a) to (d′), uniqueness included.
2. **The record and its chronology** (about 150): the atoms a family reads, admissibility as a predicate on a process, the gate
   bits and the condition atoms with the day by which each is in a stage.
3. **The feature expressions with their denotations** (about 300): §2.1's table, in the manner of `eForecast`, `eLead`, `eOdds`.
4. **The causal emitter, with agreement on admissible processes** (about 300 to 500): a `TBet` whose `r` and `y` are read from a
   process's stage and whose weights are rebuilt from the stage of their forecast day, with the fallback; `Causal` for it;
   agreement with `(wacct …).trader ε`. Then `Learner.T1`'s hypotheses `neS`, `neA`, `neR` and `WNoExploit` are theorems along
   the run of (d). *What would count as its failing:* a weight of §2.1 that needs a literal not in the stage of `d k`.
5. **The generator with its invariants** (about 400): the composed rule as a record rule `E` (the draw, the selection, the coin
   and the label from outside inputs, the booking, the gate bits), its causality, the budget invariant and (E-g) as theorems.
6. **Composition**: 4 and 5 under `exists_coupled_run`, a constructed adviser as a Lean object with the hypotheses discharged.
7. **Relative computability of the market** (large): the library's own is `LIAComputation.lean` (593) and `LIACompiler.lean` (4104) over
   `Primcodable.lean` (3598), for a firm over a fixed enumeration; a version over a list computed from the stages would reuse the
   bounded evaluators and redo the compiler's firm. Not needed for any conclusion.
8. **A class of clocked record-query machines** (large, and optional): the library's machine layer for traders that read the day
   is `Descriptions.lean` (1391) and `ClockedSim.lean` (763) with `MachineTraderEnumeration.lean` (288), and none of it has an
   oracle. It would recover E1′'s "every polynomial-time trader", which no conclusion uses.

## 7. What this does not establish

- That the market of E2 is computable, in Lean.
- That any test trader, as the Lean files define it, is a member of the family: §2 is on paper, by an emitter described in
  words, and the node counts are by hand.
- Anything for a trader that computes on earlier prices; the gate factor as a feature, or that it is none; a growing grid or
  menu; separate forecast schedules.
- A rate, a bound at an episode for the constructed market, or that a plan forecast harmless is ever admitted.
- For a constructed market in the instance: the revealing slot's frequency, a strict gain, that the misleading slot never runs,
  and whether the revealing slot is ever admitted.
- Any hypothesis about her, the record's accuracy, the outside draws or the certificate. Existence removes one kind of
  hypothesis, those on his market, from the composed conclusions; every other input of the composition's catalogue stands.
