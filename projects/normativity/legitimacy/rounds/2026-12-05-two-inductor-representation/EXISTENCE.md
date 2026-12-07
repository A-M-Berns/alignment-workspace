# E1′: a market for a causally generated record

**Standing.** Proofs on paper. No machine has checked them and no outside reader has read them.
Provenance `ci-only`. Nothing here is a registered claim. Written to be checked with the paper
open: Garrabrant, Benson-Tilsen, Critch, Soares, Taylor, *Logical Induction*, arXiv 1609.03543v5,
§3 and §5; "the paper" below. "The library" is the pinned checkout under
`lean/.lake/packages/agentFoundations/`, paths `LogicalInduction/…` relative to it. §9 says what
was read. `REPRESENTATION.md` beside this file is "the representation". All names are
provisional.

Days are indexed as in the paper, from $1$; the library indexes from $0$, so its day $n$ is the
paper's day $n+1$ and its error allowance `marketMakerError n` $=2^{-(n+1)}$ is the paper's
$2^{-n}$.

## 1. Definitions

Sentences, worlds, $\mathcal{PC}(D)$, expressible features, $n$-strategies, traders and
exploitation are the paper's Definitions 3.2.2, 3.2.3, 3.4.3, 3.4.4, 3.4.5, 3.5.1; in the
library `Sentence`, `PCWorld`, `PCWorld.ConsistentWith`, `EF`, `Strategy`, `Trader`,
`Trader.Exploits` (`Framework/Foundations.lean`, `Framework/Criterion.lean`). A **trader** is
any sequence of $n$-strategies; no computability is part of the word.

**(D1) Stages, and the order within a day.** A **stage sequence** is a sequence
$D_1\subseteq D_2\subseteq\cdots$ of finite sets of sentences. $D_n$ is everything revealed
*before the prices of day $n$ are fixed*: the logical part, and the literals of the record atoms
revealed so far. "Revealed by day $n$" means "a member of $D_n$". $D_{\le n}$ is the finite
sequence $(D_1,\dots,D_n)$; it carries the day on which each entry appeared. $\mathcal O$ is the
set of all finite nested sequences of finite sets of sentences; it is countable. On day $n$ the
order of generation is:

1. prices $P_n$;
2. if $n=d_k$: his proposal $a_k$;
3. if $n=d_k$: the selection indicator $s_k$;
4. if $n=d_k$ and $s_k=1$: the coin $C_k$;
5. execution;
6. record: a finite set $E_n$ of sentences, and $D_{n+1}=D_n\cup E_n$.

The representation's order "prices, proposal, coin, execution, record" is this one with the
selection indicator made a step of its own; `BALANCE.md` needs it fixed before the coin.

**(D2) Causal record-aware traders.** An **observation** on day $n$ is a pair
$(D_{\le n},Q_{<n})$ of a member of $\mathcal O$ and belief states $Q_1,\dots,Q_{n-1}$
(Definition 3.1.4). A **causal record-aware trader** is given by an oracle Turing machine $M$
and a polynomial $f$. On day $n$, $M$ runs on input $1^n$ for at most $f(n)$ steps. Its oracle
answers two kinds of query from the observation: "is $\sigma\in D_m$?" for a sentence $\sigma$
and $m\le n$; and "$Q_m(\sigma)$?" for $m<n$, answered by the rational written out. If $M$
halts within the bound and its output decodes to a list of pairs $(\xi_i,\phi_i)$ with each
$\xi_i$ an expressible feature of rank at most $n$, that list is its strategy; otherwise its
strategy is empty. Write $T_n(D_{\le n},Q_{<n})$ for the resulting $n$-strategy. Fix a
computable enumeration $(M_k,f_k)_{k\ge1}$ of all such pairs, and write $T^k$ for the $k$-th
trader. The **class** $\mathcal C$ is $\{T^k:k\ge1\}$.

Given the observation, $T^k_n(D_{\le n},Q_{<n})$ is one fixed $n$-strategy: its coefficients are
expressible features of the prices of days $\le n$, so it is continuous in the prices of day $n$
(Definition 3.4.1). The dependence on the observation is arbitrary.

For an infinite stage sequence $D$ and a sequence of belief states $P$, the **realised trader**
is
$$T^k[D,P]:=\bigl(T^k_n(D_{\le n},P_{<n})\bigr)_{n\ge1},$$
a trader in the sense of Definition 3.4.5 and a library `Trader`.

**(D3) Environments.** An **environment** supplies the initial stage $D_1$, the outside
randomness (the selection draws and coins of the representation's §1 and whatever else it
uses), and a rule that at step 6 of each day $n$ gives the finite set $E_n$ as a function of
everything generated so far: all stages, prices, proposals, selection indicators and coins,
revealed or not, and its own randomness. The rule need not be computable. It is asked:

- (E-a) every $D_n$ is propositionally consistent;
- (E-b) every record atom of episode $k$ has its literal in $D_{d_{k+\Delta}}$;
- (E-c) the literals of $\mathrm{Prop}$, $\mathrm A$, $\mathrm R$, $\mathrm{In}$, $\mathrm{Run}$,
  $\mathrm{Exec}$ agree with his proposals, the indicators, the coins and the schedule;
- (E-d) the coin is as in `BALANCE.md` (H1) and (H2).

The proof of E1′ uses none of (E-a) to (E-d): only that each $E_n$ is a finite set of sentences.

**(D4) The coupled run.** Given a function $\Lambda:\mathcal O\to\{\text{belief states}\}$, the
adviser's rule of the representation's §1 (a function $\alpha$ of the prices of day $d_k$ and of
$h_k\subseteq D_{d_k}$, with its declared tie-break), the schedule and an environment, the
**coupled run** is generated day by day in the order of (D1) with $P_n=\Lambda(D_{\le n})$ and
$a_k=\alpha(P_{d_k},h_k)$. It is **well founded** if every object it generates is a function of
objects generated strictly earlier in the lexicographic order (day, step) and of the outside
randomness drawn at that step.

## 2. The theorem

**Theorem E1′.** There is a total computable function $\Lambda$ from $\mathcal O$ to belief
states such that:

- **(a)** for every infinite stage sequence $D$, with $P_n:=\Lambda(D_{\le n})$ for all $n$, and
  every $k\ge1$, the realised trader $T^k[D,P]$ does not exploit $P$ relative to $D$: the set
  $\{\mathbb W(\sum_{i\le n}T^k_i[D,P](P))\mid n\ge1,\ \mathbb W\in\mathcal{PC}(D_n)\}$ is not
  both bounded below and unbounded above;
- **(b)** for every environment and every realisation of its outside randomness, the coupled run
  with this $\Lambda$ is well founded, and its stages form a stage sequence; hence, by (a), no
  trader of $\mathcal C$, realised along the run, exploits the run's prices relative to the
  run's stage sequence.

(a) is a statement about every stage sequence, so (b) holds for every realisation and not only
with probability one, and it holds for an environment that chooses its entries in reaction to
the prices and the proposals: whatever it does, what it produces is some stage sequence, and the
prices are $\Lambda$ of it. "Relative to the run's deductive process" means relative to the
realised sequence $D$, with the worlds of day $n$ those of $\mathcal{PC}(D_n)$, $D_n$ being
what was revealed before the prices of day $n$.

The theorem does not say that the market is a logical inductor in the library's sense
(`IsLogicalInductor` asks `ComputableDeductiveProcess`, which a causally generated $D$ need not
meet), and says nothing about a trader outside $\mathcal C$.

## 3. The proof

### 3.0 The construction

Fix an observation $(D_{\le n},Q_{<n})$. Every $(D_{\le i},Q_{<i})$ with $i\le n$ is determined
by it. For $k\le n$ put
$$S^k_i:=T^k_i(D_{\le i},Q_{<i})\ \ (k\le i\le n),\qquad S^k_i:=0\ \ (i<k).$$
For $b\ge1$ let $B^{b,k}_n$ be the paper's Budgeter (5.2.1) applied to the strategies
$S^k_{\le n}$, the prices $Q_{<n}$ and the sets $D_1,\dots,D_n$:

- if $\mathbb W(\sum_{i\le m}S^k_i(Q_{\le i}))\le-b$ for some $m<n$ and
  $\mathbb W\in\mathcal{PC}(D_m)$, then $B^{b,k}_n:=0$;
- otherwise
  $B^{b,k}_n:=S^k_n\cdot\inf_{\mathbb W\in\mathcal{PC}(D_n)}\bigl[\max\bigl(1,\ -\mathbb W(S^k_n)\big/\bigl(b+\mathbb W(\sum_{i\le n-1}S^k_i(Q_{\le i}))\bigr)\bigr)\bigr]^{-1}$,
  the infimum of the empty set read as $1$ (the library's convention, `EF.listMin`).

Put
$$F_n(D_{\le n},Q_{<n}):=\sum_{k\le n}\sum_{b\ge1}2^{-k-b}B^{b,k}_n,\qquad \Lambda(D_{\le n}):=\mathrm{MarketMaker}_n\bigl(F_n(D_{\le n},Q_{<n}),Q_{<n}\bigr)\ \text{ with }Q_m:=\Lambda(D_{\le m}),$$
by recursion on $n$; $\mathrm{MarketMaker}$ is the paper's 5.1.2. These are the paper's (5.3.2)
and 5.4.1 with two changes: the strategy of trader $k$ on day $i$ is computed from the
observation of day $i$, and the sets $D_m$ are read from the observation where the paper
computes them from $m$.

**Lemma 1 (the run's market is the paper's algorithm over the realised traders).** Let $D$ be an
infinite stage sequence, $P_n=\Lambda(D_{\le n})$, and $\bar T^k:=T^k[D,P]$. Then for every $n$,
$F_n(D_{\le n},P_{<n})$ is the $n$-strategy that the paper's formula (5.3.2) defines for the
deductive process $D$, the price history $P_{\le n-1}$ and the sequence of traders
$(\bar T^k)_{k\ge1}$ in the place of its enumeration; and $P$ is the sequence that the recursion
of 5.4.1 defines from it.

*Proof.* (5.2.1) and (5.3.2) on day $n$ refer to the traders only through the strategies
$\bar T^k_i$, $k\le i\le n$; to the process only through $D_m$, $m\le n$; to the market only
through $P_{\le n-1}$. By (D2), $\bar T^k_i=T^k_i(D_{\le i},P_{<i})=S^k_i$ computed from the
observation $(D_{\le n},P_{<n})$. So the two formulas agree term by term, and the recursions for
$P$ agree by induction on $n$. $\square$

After Lemma 1 the objects are those of the paper for one fixed deductive process and one fixed
sequence of traders, and steps (i) to (iv) apply its lemmas to them. What has to be checked at
each step is that the lemma's proof uses neither that $D$ is computable or known in advance, nor
that the traders are those of the paper's enumeration.

### 3.1 (i) Price selection

*The paper.* Lemma 5.1.1: for any $n$-strategy $T_n$ and any belief history
$\mathbb P_{\le n-1}$ there is a valuation $\mathbb V$ supported on the support of $T_n$ with
$\mathbb W(T_n(\mathbb P_{\le n-1},\mathbb V))\le0$ **for all worlds $\mathbb W\in\mathcal W$**.
Its proof is Brouwer's theorem for the map
$\mathbb V(\phi)\mapsto\max(0,\min(1,\mathbb V(\phi)+T_n(\mathbb P_{\le n-1},\mathbb V)[\phi]))$
on a finite-dimensional cube; continuity is in $\mathbb V$, the prices of day $n$, with
$\mathbb P_{\le n-1}$ fixed. 5.1.2: a rational belief state $\mathbb P$ with
$\mathbb W(T_n(\mathbb P_{\le n-1},\mathbb P))\le2^{-n}$ for all worlds, found by search.
Lemma 5.1.3: the resulting market is not exploited by the trader it faces "relative to any
deductive process", because $\mathbb W(\sum_{i\le n}T_i(\bar{\mathbb P}))<1$ for all worlds and
all $n$. Library: `fixed_point_lemma`, `MarketMaker`, `MarketMaker_worldValue_le`,
`marketMaker_day_value_le`, `marketMaker_not_exploited` (`Construction/MarketMaker.lean`), the
last stated for every `Trader` and every `DeductiveProcess`.

*What is used.* The bound is over all worlds, propositionally consistent or not, and no
deductive process occurs in 5.1.1 or 5.1.2. So, with $\bar F_n:=F_n(D_{\le n},P_{<n})$, which is
an $n$-strategy by §3.3:
$$\mathbb W\bigl(\bar F_n(P_{\le n})\bigr)\le2^{-n}\quad\text{for every }n\text{ and every world }\mathbb W.\tag{1}$$
No entry of $D$ later than $D_n$ enters, because none enters $\bar F_n$.

### 3.2 (ii) Budgeting

*The paper.* Lemma 5.2.2, for "any trader" $\bar T$ and "any sequence of belief states"
$\bar{\mathbb P}$, with $B^b_n$ the Budgeter's day-$n$ strategy: (1) if
$\mathbb W(\sum_{i\le m}T_i(\bar{\mathbb P}))>-b$ for all $m\le n$ and
$\mathbb W\in\mathcal{PC}(D_m)$, then $B^b_n(\bar{\mathbb P})=T_n(\bar{\mathbb P})$; (2) for all
$n$ and $\mathbb W\in\mathcal{PC}(D_n)$, $\mathbb W(\sum_{i\le n}B^b_i(\bar{\mathbb P}))\ge-b$;
(3) if $\bar T$ exploits $\bar{\mathbb P}$ relative to $\bar D$, so does $\bar B^b$ for some
$b$. Library: `BudgeterAt_value_eq_of_safe`, `budgetedTrader_netWorth_floor`,
`exists_budgetedTrader_exploits` (`Construction/Budgeter.lean`), each for an arbitrary
`DeductiveProcess` and an arbitrary `Trader`, with no computability hypothesis.

*What the proofs use of $D$.* That the sets are finite, and that they are nested: in part 2 the
denominator $b+\mathbb W(\sum_{i\le n-1}T_i)$ is positive for $\mathbb W\in\mathcal{PC}(D_n)$
because the first clause failed at $m=n-1$ for the worlds of $\mathcal{PC}(D_{n-1})$ and
$\mathcal{PC}(D_n)\subseteq\mathcal{PC}(D_{n-1})$ (the library's proof invokes `DP.mono` at this
point). Computability of $D$ is used once, in the proof of 5.2.1, to obtain $D_n$ from $n$
("the set of sentences $D_n$ is computable given $n$, because $\bar D$ is computable by
definition"); here $D_n$ is in the observation. So 5.2.2 holds for every stage sequence, every
trader and every sequence of belief states: in particular for $D$, $\bar T^k$ gated at $k$, and
$P$.

*What the Budgeter reads.* The first clause is a function of $S^k_{<n}$, $Q_{<n}$ and
$D_1,\dots,D_{n-1}$. In the second, each $b+\mathbb W(\sum_{i\le n-1}S^k_i(Q_{\le i}))$ is a
positive rational constant, $\mathbb W(S^k_n)$ is an expressible feature of the prices of day
$n$, and the infimum is over the finitely many restrictions of worlds of $\mathcal{PC}(D_n)$ to
the atoms occurring in $D_n$ and in the traded sentences (the paper's proof of 5.2.1; library
`budgetAtoms`, `budgetScaleFeature`, `budgetScaleFeature_rank_le`). So $B^{b,k}_n$ is a function
of the observation, is an $n$-strategy, and is continuous in the prices of day $n$. The paper's
clause is "for some $m<n$", and the library's `priorBudgetBreach` scans `List.range n`: neither
reads a stage later than $D_n$.

**Lemma 2 (a budget holds under every continuation).** Let $D_{\le n}$, $P_{\le n}$ and
strategies $T_{\le n}$ be given, and $B^b_i$, $i\le n$, the budgeted strategies. For every stage
sequence $D'$ with $D'_m=D_m$ for $m\le n$, every $n'\ge n$ and every
$\mathbb W\in\mathcal{PC}(D'_{n'})$: $\ \mathbb W(\sum_{i\le n}B^b_i(P_{\le i}))\ge-b$.

*Proof.* $B^b_i$ for $i\le n$ reads only $D_{\le i}$, $P_{<i}$ and $T_{\le i}$, so it is the
same under $D'$. $D_n=D'_n\subseteq D'_{n'}$, so
$\mathcal{PC}(D'_{n'})\subseteq\mathcal{PC}(D_n)$. Part 2 of 5.2.2 at day $n$ gives the bound
for every world of $\mathcal{PC}(D_n)$. $\square$

So the holdings a budgeted trader has acquired by day $n$ are worth at least $-b$ in every world
that any later stage of any continuation of the record leaves plausible; the Budgeter needs no
forecast of the record. If some $D_n$ is inconsistent, $\mathcal{PC}(D_m)=\emptyset$ for
$m\ge n$, the set in Definition 3.5.1 gains no element from day $n$ on, and parts 2 and 3 are
unaffected; (E-a) is not needed for E1′.

### 3.3 (iii) The firm

*The paper.* 5.3.2: with $C_n$ an integer exceeding $\sum_{i\le n}\lVert S^k_i(\bar{\mathbb V})\rVert_1$
for all $k\le n$ and all valuation sequences, obtained from the syntax of the strategies, part 1
of 5.2.2 gives $B^{b,k}_n=S^k_n$ for $b>C_n$, and the double sum is
$\sum_{k\le n}\sum_{b\le C_n}2^{-k-b}B^{b,k}_n+\sum_{k\le n}2^{-k-C_n}S^k_n$, a finite sum of
$n$-strategies. Library: `Strategy.absBound`, `tradingFirmCutoff`, `tradingFirmWeight`,
`TradingFirmAt` (`Construction/TradingFirm.lean`).

*What changes.* The strategies $S^k_i$, $k\le i\le n$, are read off the observation: the firm on
day $n$ evaluates each constituent trader's earlier strategies on the observations of the
earlier days, which are sub-sequences of the day's own. $C_n$ is computed from their syntax.
Hence $F_n(D_{\le n},Q_{<n})$ is a function of the observation, a finite sum of $n$-strategies,
and continuous in the prices of day $n$. The library's `TradingFirmAt` is this object for its
own enumeration `enumeratedTrader`, which reads no record; the form with an arbitrary sequence
of traders is not in the library.

### 3.4 (iv) No trader of the class exploits

Fix an infinite stage sequence $D$, $P=\Lambda[D]$, $\bar T^k=T^k[D,P]$, $\bar F=(\bar F_n)_n$.
Suppose $\bar T^k$ exploits $P$ relative to $D$.

1. *The gated trader exploits.* $\bar S^k$ ($\bar T^k$ silenced before day $k$) satisfies
   $\mathbb W(\sum_{i\le n}\bar S^k_i(P))\ge\mathbb W(\sum_{i\le n}\bar T^k_i(P))-\sum_{i<k}\lVert\bar T^k_i(P)\rVert_1$
   for every $n$ and world; the subtracted term is one finite number. (Paper, proof of 5.3.3;
   library `Trader.Exploits.gate`.)
2. *Some budgeted version exploits.* By part 3 of 5.2.2 there is $b$ with
   $\bar B^{b,k}$ exploiting $P$ relative to $D$.
3. *The firm exploits.* For every $n$ and $\mathbb W\in\mathcal{PC}(D_n)$,
   $\mathbb W(\sum_{i\le n}\bar F_i)-2^{-k-b}\,\mathbb W(\sum_{i\le n}\bar B^{b,k}_i)=\sum_{(k',b')\ne(k,b)}2^{-k'-b'}\,\mathbb W(\sum_{i\le n}\bar B^{b',k'}_i)\ge\sum_{k',b'}2^{-k'-b'}(-b')\ge-2$,
   by part 2 of 5.2.2 for each $(k',b')$. So $\bar F$'s plausible worths are bounded below and,
   with $\bar B^{b,k}$'s, unbounded above. (Paper, proof of 5.3.3; library
   `tradingFirmTrader_residual_floor`, `trading_firm_dominance_of_covered`.)
4. *It does not.* By (1), $\mathbb W(\sum_{i\le n}\bar F_i(P))\le\sum_{i\le n}2^{-i}<1$ for every
   $n$ and every world. (Paper, Lemma 5.1.3 and Theorem 5.4.2; library
   `liaTrader_not_exploited`, `lia_no_efficient_trader_exploits` in `Construction/LIA.lean`.)

Contradiction; this proves (a). Every inequality in 1 to 4 is for one fixed pair of sequences
$(D,P)$ and holds for each $n$ and each $\mathbb W\in\mathcal{PC}(D_n)$ separately. None asks
that $D$ be computable, fixed before the prices, or independent of them: $D$ enters through the
sets $\mathcal{PC}(D_n)$ and their nesting only. The proof of 5.3.3 uses of its enumeration only
the index $k$ at which the exploiting trader stands; the statement of 5.3.3 is for the paper's
enumeration of efficiently computable traders, and it is the proof, applied after Lemma 1, that
is used here.

*Where the paper and the library use that $D$ is computable or fixed.* The paper: in
Definition 3.2.1 (a deductive process is a computable sequence); in the proof of 5.2.1, quoted
above; and so that the market is a computable sequence (Definition 3.1.3, 5.4.1). Lemma 5.1.3
is stated for "any deductive process". The library: `DeductiveProcess` has the fields `D` and
`mono` and no other; `ComputableDeductiveProcess` is a separate predicate, used in
`IsLogicalInductor.processComputable` and to obtain `ComputableMarket`;
`lia_no_efficient_trader_exploits` takes an arbitrary `DeductiveProcess`.

### 3.5 Computability of $\Lambda$, and (b)

$\Lambda$ is total: every step above is defined for every member of $\mathcal O$. It is
computable as a function of the finite object $D_{\le n}$: the machines $M_k$, $k\le i\le n$,
are run for $f_k(i)$ steps with oracle answers computed from $D_{\le i}$ and the recomputed
$Q_{<i}$; the Budgeter's clauses are finite scans over truth assignments to finitely many atoms
(proof of 5.2.1); $C_n$ is computed from syntax (proof of 5.3.2); the price search terminates
(proof of 5.1.2). It is an algorithm with the revealed stages as input, and uses no oracle for
anything not yet revealed. No bound on its running time is claimed.

*(b).* By induction on the day. Suppose $D_{\le n}$, and everything of earlier days, generated.
Step 1: $P_n=\Lambda(D_{\le n})$. Step 2: $a_k=\alpha(P_{d_k},h_k)$, $h_k\subseteq D_{d_k}$.
Steps 3 and 4: outside randomness, and for $s_k$ the eligibility of $k$, which is a function of
$a_k$ and of earlier starts. Step 6: $E_n$ is the environment's function of all of these.
$D_{n+1}=D_n\cup E_n$ is finite and contains $D_n$. Each object is a function of earlier ones,
and the stages form a stage sequence; (a) applies to it. $\square$

**Remark (traders that read no record).** For the library's class `EfficientlyComputable`, whose
traders see only the day, the corresponding statement follows from declarations of the library
and a short argument that is not itself in Lean: `lia_no_efficient_trader_exploits` holds for
every `DeductiveProcess`; and `liaStates DP n` depends on `DP` only through the stages up to
day $n$, by `exists_liaPrefixFromStagesAtFuel` (the bounded recurrence over a stage table
succeeds for every table) with `liaPrefixFromStagesAtFuel_sound` and `liaStatePrefix_eq_ofFn`
(its result is the list of `liaStates DP i` for any `DP` agreeing with the table on the days
computed), in `Construction/LIAComputation.lean`. The test traders of §5 are not in that class.

## 4. The seven checks

The representation's list under E1′, in its numbering.

### 4.1 The enumeration and its syntactic guarantees

*The paper.* Proposition 5.3.1: from an enumeration of pairs (machine, polynomial), the trader
$\mathrm{ECT}(M,f,\cdot)$ runs $M(n)$ for $f(n)$ steps and returns its output if that is a valid
$n$-strategy and $0$ otherwise; every index is an efficiently computable trader and every such
trader occurs. Library: `enumeratedTrader`, `enumeratedTrader_efficient`,
`exists_enumeratedTrader_eq` (`Construction/MachineTraderEnumeration.lean`); validity, the rank
bound included, is enforced by `strategyOfTokens` (`Framework/Criterion.lean`), which returns
the empty strategy on anything else.

*What changes.* The machine has the oracle of (D2). *Proof.* Each index is total by the clock
and the decoder's fallback, and its output is an $n$-strategy by the decoder's validation;
the class is by definition the set of indices, so coverage has nothing to prove. No machine
model for the oracle is fixed here beyond (D2).

### 4.2 Continuity in the current prices, the observation fixed

*The paper.* Definitions 3.4.1 and 3.4.3: an expressible feature is continuous; the proof of
5.1.1 uses continuity in the valuation of day $n$ with $\mathbb P_{\le n-1}$ fixed. Library:
`EF.continuous_denote`, `continuous_priceAdjustment`.

*What changes.* Nothing in the argument: with the observation fixed, $S^k_n$, $B^{b,k}_n$ and
$F_n$ are fixed $n$-strategies (§3.0, §3.2, §3.3). A trader's dependence on the record and on
earlier prices may be discontinuous; the fixed point is taken in the prices of day $n$ only.

### 4.3 Budgeting uses only the revealed process, and stays valid under any continuation

§3.2: the Budgeter on day $n$ reads $D_1,\dots,D_n$ and no later stage; Lemma 2.

### 4.4 Price selection uses no future entry

*The paper.* 5.1.1 and 5.1.2 mention no deductive process. *What changes.* The strategy handed
to $\mathrm{MarketMaker}$ on day $n$ is $F_n(D_{\le n},Q_{<n})$. *Proof.* By §3.0, $\Lambda$ is
defined on $\mathcal O$ by recursion on the length of its argument, so $P_n$ is a function of
$D_{\le n}$ alone: two stage sequences that agree through day $n$ have the same prices through
day $n$.

### 4.5 The resource convention

*The paper.* Definition 3.3.1: polynomial time in $n$, $n$ in unary; a trader emits its
strategy, and the market, which is computable with no time bound, evaluates it. Library:
`EfficientlyComputable`, on `unaryDay n`.

*Declared here.* Time: $f(n)$ steps on input $1^n$, an oracle query costing the length of its
question and of its answer. Record access: by query, so no bound on the size of $D_n$ is
needed; were the observation instead written on an input tape, its length would have to be
polynomial in $n$ for the bound to leave the trader able to read it. Sentence generation, mesh
and day indexing are conditions on particular traders (§5), not on the class. Arithmetic: a
trader performs none on prices; it writes expressible features, whose values the market
computes. Output size: at most $f(n)$. What is not shown: that $\Lambda$ is computable is
argued in §3.5 from the paper's three computability proofs with the stages as input, and is not
proved against a machine model.

### 4.6 The order of generation within a day

(D1), and the induction of §3.5 (b). The one point of substance is that the stage the traders
and the Budgeter see on day $n$, the stage that defines the worlds of day $n$ in
Definition 3.5.1, and the stage the test traders' settlement refers to (§5) are the same set
$D_n$, fixed before the prices of day $n$.

### 4.7 Measurability

**Lemma 3.** In the coupled run, for every $n$ the belief state $P_n$ is a function of
$D_{\le n}$, and for every $k$ the proposal $a_k$, the estimates $g_k(x)$ and the forecasts
$\hat\ell_{k,i}(x)$, for every slot $x$ and coordinate $i$, are functions of $D_{\le d_k}$.
Consequently, on any probability space on which each $D_{\le n}$ is a random element of the
countable set $\mathcal O$ (with all its subsets measurable), these are random variables
measurable with respect to $\sigma(D_{\le d_k})$, and so with respect to any $\sigma$-algebra
containing everything generated before step 3 of day $d_k$.

*Proof.* $P_n=\Lambda(D_{\le n})$. The estimates and forecasts are the representation's
functions of $P_{d_k}$; $a_k=\alpha(P_{d_k},h_k)$ and $h_k$ is the set of record literals in
$D_{d_k}$. A function on a countable set with the discrete $\sigma$-algebra is measurable, so no
regularity of $\Lambda$ or $\alpha$ is needed. $\square$

This is the statement `BALANCE.md` uses, at its hypothesis on $x_k$. If the tie-break of
$\alpha$ is randomised, its randomness is drawn before step 3 and the conclusion stands with
$\sigma(D_{\le d_k})$ enlarged by it.

## 5. The test traders are in the class

The test traders are, for each family `T : TBet` among `bS x`, `bA i x`, `bR i` of
`Learner`, each side `up`, account `j < T.lag + 1` and rational `ε` in $(0,1/6]$, the trader
`(T.acct up j).trader ε` of `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`. On a day
that is no forecast day it trades nothing. On day $d_k$ with $k\equiv j \pmod{\texttt{lag}+1}$
it trades the $2\,\texttt{mesh}\,k$ entries of `T.units up k (T.mesh k)`, each coefficient
multiplied by `ε` times `eWealth ε k`. `eWealth ε k` is the product over $k'<k$ of
$1+\varepsilon\cdot$ `eVal (d k') (unit k')`: an expressible feature of the prices of the days
$d_{k'}$, in which the realised truth values of the sentences of episode $k'$ occur as the
constants $0$ and $1$. The unit coefficients (`eGt`, `eFc` of `CalledOffBet.lean`) have a size
independent of $k$ and contain the constant $\eta_k^{-1}$.

**What the trader must read, and when.** Only the truth values in `eWealth ε k`: for each
earlier episode $k'$ of the same account, so $k'\le k-\texttt{lag}-1$, whether $\psi_{k'}$ holds
and, where it does, whether each threshold $\phi_{k',t}$ holds. They are available on day $d_k$
when the record atoms occurring in $\psi_{k'}$ and $\phi_{k',t}$ have their literals in
$D_{d_{k'+\texttt{lag}+1}}\subseteq D_{d_k}$:

| family | condition $\psi_k$ | thresholds $\phi_{k,t}$, $t<$ mesh | literals needed by day | lag |
|---|---|---|---|---|
| `bS x` | $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$ | "$\tilde S_k>t/M_k$" | $d_{k+\Delta}$ | $\Delta-1$ |
| `bA (j,s) x` | $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | $\Lambda^{j,t}_{k+s}$, mesh $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |
| `bR (j,s)` | $\mathrm R_k$ | $\Lambda^{j,t}_{k+s}$, mesh $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |

This is (E-b). The trader obtains each value by two queries per atom, for the atom and its
negation in $D_{d_k}$. The first row needs threshold atoms of the normalised score
$\tilde S_k$ itself: thresholds of $V_k$ on the grid $t/M_k$ together with $N_k$ do not
determine them.

**The resource bound.** No rational stake is ever computed by the trader: the stake is the
feature `eWealth`, written out, and evaluated by the market. So the bit-size of the settled
wealth as an exact rational, for which no polynomial bound is available (it is a product of $k$
factors in prices whose size the price search does not bound), does not enter, and no rounding
of the stake is needed; the Lean test traders are the traders of the class as they stand. What grows is the
size of the written feature. Counting constructors, with $c_0$ a bound on the unit
coefficients: `eVal` of episode $k'$ has size at most $2M_{k'}(c_0+5)$, `eWealth ε k` at most
$w_k:=1+\sum_{k'<k}(2M_{k'}(c_0+5)+4)$, and the day-$d_k$ strategy, in which `eWealth ε k` is
written once per entry, at most $2M_k(w_k+c_0+3)$. The constants are $\varepsilon$, $1/M_k$,
$\eta_k^{-1}=2^k$ and $0,\pm1$, of bit-length $O(k)$. So the trader is within a polynomial
bound in the day when:

- (R1) $n\mapsto$ "is $n$ a forecast day, and of which episode" is computable in time polynomial
  in $n$ (for instance $d_k=3k$);
- (R2) $M_k\le q(d_k)$ for a nondecreasing polynomial $q$; then
  $2M_k(w_k+c_0+3)=O(d_k\,q(d_k)^2)$, since $k\le d_k$. A mesh growing faster than every polynomial in the forecast day takes the trader
  out of the class;
- (R3) the sentences $\psi_k$, $\phi_{k,t}$ are produced from $(k,t)$ and the family's indices
  in time polynomial in $d_k$;
- (R4) (E-b), with each record fact revealed as a literal of its atom.

**Proposition 4.** Under (R1) to (R4), for every stage sequence $D$ satisfying (E-b) and every
test trader $\tau$ there is $k$ with $T^k[D,P]=\tau$ for every $P$, where $\tau$ is built from
the truth values that $D$ eventually reveals.

*Argument.* The machine, on day $n$: decides by (R1) whether $n=d_k$ with $k$ in its account,
and writes nothing otherwise; queries the literals above, which by (R4) are in $D_{d_k}$;
writes the entries of `(T.acct up j).trades ε k` by (R2), (R3). Its output is the same list of
pairs as the Lean definition's, because that definition is a syntactic recursion in the same
data. The polynomial clock is chosen above the count.

*Gaps.* (G1) The count above is of feature constructors and constant bit-lengths. That the
emission is polynomial-time in the paper's exact encoding of strategies, or the library's
(`strategyOfOutput`, through `unRpn` and `undigitize`), was not checked; the Lean file's own
header lists "that any test trader is efficiently computable" as not proved. (G2) `Learner`
allows each family its own forecast days; here all share $d_k$.

## 6. Corollary

**Corollary 5.** Let the coupled run use $\Lambda$ of Theorem E1′, the adviser's rule of the
representation's §1, floors $\eta_k=2^{-k}$, meshes $M_k\to\infty$ with (R1) to (R3), and an
environment satisfying (E-a) to (E-c). Along every realisation, with the families of the table
of §5, `mkt` the run's prices, `DP` the run's stage sequence and the record sequences read off
the record, the fields and hypotheses of `Learner` and `Learner.T1` that are not conditions on
the record hold, given Proposition 4:

| field or hypothesis | how it is met |
|---|---|
| `hS`, `hA`, `hR`: `price_nonneg` | belief states take values in $[0,1]$ |
| `hS`, `hA`, `hR`: `floor_summable` | $\sum_k2^{-k}\le2$ |
| `mesh_S`, `mesh_A`, `mesh_R` | $M_k\to\infty$, the same mesh for every slot |
| `neS`, `neA`, `neR` | Theorem E1′ (a), with Proposition 4 identifying each test trader with a realised trader of $\mathcal C$ |
| `h1 : B1A`, `h2 : B2` of `T1` | his rule proposes only admissible slots and one within $\varepsilon_k$ of the best admissible by $g_k$; `fhat` is the R-conditioned forecast at the reference slot and the A-conditioned one elsewhere, as in §1 |
| `hε`, `hα` of `T1` | definitions of $\bar\varepsilon$, $\bar\alpha$; they exist when the tolerances are bounded |

The remaining ones are conditions on the record or the coin: `settled` (E-b, with the lags of
§5) and `consistent` (E-a); `bS_r`, `bA_r`, `bR_r`, `sA_runs`, `sR_ref`, `sA_ne` (E-c and the
schedule); `bS_reads`, `bA_reads`, `bR_reads` (the threshold atoms mean what they say); the
ranges of `V`, `N`, `L`; `hP` (his proposal is executed infinitely often); and `h4`, `hA`, `hR`
of `T1`, which by `BALANCE.md` hold with probability one on the event that infinitely many
episodes are selected.

**Not met as stated.** (1) `neS`, `neA`, `neR` rest on Proposition 4 and so on gap (G1). (2)
`bS_reads` needs threshold atoms of $\tilde S_k$ in the record (§5); the representation's §1
says only that $V_k$ and $N_k$ are "recorded the same way". (3) `h4`, `hA`, `hR` hold almost
surely and on an event, not along every realisation; so T1's conclusion for the coupled run is
an almost-sure statement on that event, while `neS`, `neA`, `neR` hold surely.

## 7. Confidence

| step | class | the gap, or what the class rests on |
|---|---|---|
| (i) price selection | routine by the paper | 5.1.1 to 5.1.3; the bound is over all worlds and mentions no deductive process |
| (ii) budgeting | proved here | Lemma 2; 5.2.2 itself is the paper's, for any trader and any nested finite sets |
| (iii) the firm | routine by the paper | 5.3.2, with the strategies read from the observation; the library's `TradingFirmAt` is for its own enumeration only |
| (iv) no exploitation | proved here | Lemma 1, then the proofs of 5.3.3 and 5.4.2 for one fixed $(D,P)$. Rests on reading the proof of 5.3.3 as using nothing of the enumeration but an index; 5.3.3 as stated is for the paper's enumeration, and no Lean declaration covers an arbitrary sequence of traders |
| check 1, enumeration | proved here | by definition, total by the clock and the decoder; no oracle machine model fixed beyond (D2) |
| check 2, continuity | routine by the paper | Definitions 3.4.1, 3.4.3; the observation is fixed during the day |
| check 3, budgeting on the revealed process | proved here | Lemma 2 and the reading of (5.2.1): no stage after $D_n$ |
| check 4, no future entry in price selection | proved here | $\Lambda$ is defined by recursion on the length of $D_{\le n}$ |
| check 5, resource convention | argued, with the gap named | the convention is declared; computability of $\Lambda$ is argued from the paper's proofs of 5.1.2, 5.2.1, 5.3.2 with the stages as input and is not proved against a machine model; no time bound for the market |
| check 6, order within a day | proved here | induction on the day; the selection indicator added as a step before the coin |
| check 7, measurability | proved here | Lemma 3; countability of $\mathcal O$ |
| test traders in the class | argued, with the gap named | (G1): polynomial-time emission checked by counting constructors, not in the paper's or the library's encoding. Needs (R1) to (R4); a mesh super-polynomial in the forecast day fails (R2) |
| corollary | argued, with the gap named | inherits (G1); `bS_reads` needs score threshold atoms the representation does not name; `Balance` and the divergence of the two counts are almost sure on an event (`BALANCE.md`), not sure |

## 8. What this does not establish

- That the market is a logical inductor in the library's sense, or satisfies any property of the
  paper's §4 that is proved from traders outside $\mathcal C$ or from a computable process.
- Anything in Lean. The only kernel-checked existence statement near this one is the Remark of
  §3.5, for traders that read no record, and its gluing step is on paper.
- A time bound for $\Lambda$, or a rate.
- That an environment meeting (E-a) to (E-c) and T1's conditions (iii), (iv) exists; those are
  hypotheses on the world.
- Non-exploitation by traders with more than polynomial time, or with access to anything not
  yet revealed.

## 9. Sources

Read first-hand in this session: the paper, arXiv 1609.03543v5 as fetched from arxiv.org,
printed pages 14 to 20 (Definitions 3.0.1 to 3.5.1) and 50 to 57 (§5.1 to §5.4 with their
proofs, which in this version stand in the section and not in an appendix). The library:
`Framework/Foundations.lean` whole; `Framework/Criterion.lean`, the declarations named above
and their docstrings; `Construction/LIA.lean` whole; `Construction/Budgeter.lean`,
`TradingFirm.lean`, `MarketMaker.lean`, `MachineTraderEnumeration.lean`, `LIAComputation.lean`,
the module docstrings and the statements and proofs of the declarations named above.
`CalledOffBet.lean` and `CalledOffLearner.lean`: the docstrings and the definitions of `Bet`,
`Acct`, `TBet`, `Learner` and `Learner.T1`.

Not read: the paper's Appendix A.2 (the grammar of expressible features), its Theorem 3.6.1,
§4 and §7.3, which are cited here only through `READING.md` §1 or not at all;
`Construction/Brouwer.lean` and `Construction/LIACompiler.lean`; the proofs in the library
files beyond the declarations named. Every paper label and declaration name above was checked
against its source in this session.
