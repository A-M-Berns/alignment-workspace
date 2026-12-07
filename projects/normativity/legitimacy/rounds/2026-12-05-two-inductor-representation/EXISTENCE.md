# E1′: a market for a causally generated record

**Standing.** Proofs on paper. No machine has checked them. Two outside mathematical readings
(reviews 62 and 63, `REVIEWS.md`), each of an earlier text with identifiers replaced by `[ref]`.
The second found the proof of Theorem E1′ (a) convincing and self-contained and Proposition 4's
construction sound, and asked for the changes now made in (D3), Lemma B, §5 and §6. Neither
reading checked the cited paper's exact numbering or wording, the library's declarations, the
node counts of §5, or the correspondence of §6 with the Lean fields; nobody outside has read the
present text. Provenance `ci-only`. Nothing here is a registered claim.
"The paper" is Garrabrant, Benson-Tilsen, Critch, Soares, Taylor, *Logical Induction*, arXiv
1609.03543v5, §3 and §5. "The library" is the pinned checkout under
`lean/.lake/packages/agentFoundations/`, paths `LogicalInduction/…` relative to it.
`REPRESENTATION.md` beside this file is "the representation". Steps (i) to (iv) of §3 are proved
here in full; the paper and the library are named beside each as the place where the same
argument stands for a computable process, and no step rests on them. §9 says what was read. All
names are provisional.

Days are indexed from $1$, as in the paper, except in §5. The library indexes from $0$: its day
$n$ is day $n+1$ here, its stage `DP.D n` is $D_{n+1}$, and its error allowance
`marketMakerError n` is the allowance of day $n+1$ here:
$\epsilon_{\rm library}(n)=\epsilon_{\rm here}(n+1)=2^{-(n+1)}$.

## 1. Definitions

Sentences are propositional formulas over atoms indexed by the naturals (library `Sentence`). A
**world** $\mathbb W$ is a truth assignment to the atoms, extended to sentences; for a finite
set $D$ of sentences, $\mathcal{PC}(D)$ is the set of worlds in which every member of $D$ is
true (`PCWorld.ConsistentWith`). A **belief state** is a function from sentences to
$[0,1]\cap\mathbb Q$ that is $0$ outside a finite set. A **feature** of rank at most $n$ is an
expression built from rational constants and price variables $\phi^{*m}$, $m\le n$, by sum,
product, maximum and the safe reciprocal $x\mapsto\max(1,x)^{-1}$ (library `EF`; the library's
two sharing constructors abbreviate such expressions). An **$n$-strategy** is a finite list of
pairs (feature of rank at most $n$, sentence). Evaluated at belief states $V_1,\dots,V_n$ it is a
finite combination of sentences with real coefficients, and its **value** in a world is
$\mathbb W(S(V))=\sum_i\xi_i(V)\,(\mathbb W(\phi_i)-V_n(\phi_i))$: the shares bought, less their
price. A **trader** is any sequence of $n$-strategies, $n\ge1$; no computability is part of the
word. A trader $T$ **exploits** $P$ relative to a nested sequence $D$ of finite sets of
sentences if the set
$\{\mathbb W(\sum_{i\le n}T_i(P))\mid n\ge1,\ \mathbb W\in\mathcal{PC}(D_n)\}$ is bounded below
and not bounded above (paper, Definition 3.5.1; library `Trader.Exploits`).

Three properties of features are used and no other: a feature is **continuous** in the prices;
at rational prices its value is a rational computed exactly from its syntax; and with
$\beta(q)=|q|$, $\beta(\phi^{*m})=1$, $\beta(\xi+\zeta)=\beta(\xi)+\beta(\zeta)$,
$\beta(\xi\zeta)=\beta(\xi)\beta(\zeta)$, $\beta(\max(\xi,\zeta))=\max(\beta(\xi),\beta(\zeta))$,
$\beta(\max(1,\xi)^{-1})=1$, $|\xi(V)|\le\beta(\xi)$ at all prices in $[0,1]$. The **norm** of a
strategy is $\lVert S\rVert:=\sum_i\beta(\xi_i)$, a rational computed from syntax; since
$|\mathbb W(\phi)-V_n(\phi)|\le1$, it bounds the absolute value of the strategy, cash included,
in every world at every valuation:
$$|\mathbb W(S(V))|\le\lVert S\rVert .\tag{N}$$

**(D1) Stages, and the order within a day.** A **stage sequence** is a sequence
$D_1\subseteq D_2\subseteq\cdots$ of finite sets of sentences. $D_n$ is everything revealed
*before the prices of day $n$ are fixed*: the logical part, and the literals of the record atoms
revealed so far. $D_{\le n}$ is the finite sequence $(D_1,\dots,D_n)$. $\mathcal O$ is the set
of all finite nested sequences of finite sets of sentences, the empty one included; it is
countable. On day $n$ the order of generation is:

1. prices $P_n$;
2. if $n=d_k$: the history $h_k$, the set of record literals in $D_{d_k}$, and his proposal $a_k$;
3. if $n=d_k$: the selection indicator $s_k$;
4. if $n=d_k$ and $s_k=1$: the coin $C_k$;
5. execution: the slot $x_k$ that runs in episode $k$;
6. record: a finite set $E_n$ of sentences, and $D_{n+1}=D_n\cup E_n$.

**(C) Conventions**, fixed once.

- *Encodings.* A sentence is its formula written over a finite alphabet, atom indices in binary.
  A stage is a list of sentences. A rational is a sign and a numerator and denominator in
  binary. A belief state is a finite list of pairs (sentence, rational). A feature is its
  expression tree in prefix form, each leaf written in full; a strategy is a list of pairs
  (feature, sentence). The encoded length of a strategy is at most its number of tree nodes
  times the greatest length of a leaf or constructor token, plus the lengths of its sentences.
  An encoding with polynomial-time translations to and from this one defines the same class
  below.
- *Machines and clocks.* $(M_k,f_k)_{k\ge1}$ is a computable enumeration of all pairs of an
  oracle Turing machine and a clock $f(n)=n^c+c$, $c\ge1$ an integer. Every polynomial is below
  one of these clocks.
- *Queries.* A query is a string decoding to "is $\sigma\in D_m$?" or "$Q_m(\sigma)$?". The
  first is answered yes or no when $m\le n$; the second by the rational written out when $m<n$.
  A string that decodes to neither, or names a later day, is answered by a fixed symbol.
- *Charging.* A query costs the length of the question plus the length of the answer. If the
  answer is longer than what remains of the clock, the run is interrupted.
- *Validation.* The output is accepted if it decodes to a list of pairs (feature, sentence)
  with every price variable of a day at most $n$; this is decidable from the string. A run that
  is interrupted, does not halt within the clock, or is not accepted has the empty strategy.
- *Price search.* For a finite set $R$ of sentences, listed in the length-then-lexicographic
  order of their encodings, the rational points of $[0,1]^R$ are searched in the order: common
  denominator $N=1,2,\dots$, and for each $N$ lexicographically in the numerators.
- *The empty prefix.* $\Lambda$ of the empty sequence is the belief state that is $0$ everywhere.

**(D2) Causal record-aware traders.** An **observation** on day $n$ is a pair
$(D_{\le n},Q_{<n})$ of a member of $\mathcal O$ of length $n$ and belief states
$Q_1,\dots,Q_{n-1}$. The $k$-th **causal record-aware trader** runs $M_k$ on input $1^n$ for at
most $f_k(n)$ steps under the conventions (C), with queries answered from the observation;
$T^k_n(D_{\le n},Q_{<n})$ is the resulting $n$-strategy. The **class** $\mathcal C$ is
$\{T^k:k\ge1\}$. Given the observation, $T^k_n(D_{\le n},Q_{<n})$ is one fixed $n$-strategy,
continuous in the prices of day $n$; its dependence on the observation is arbitrary. For an
infinite stage sequence $D$ and a sequence of belief states $P$, the **realised trader** is
$$T^k[D,P]:=\bigl(T^k_n(D_{\le n},P_{<n})\bigr)_{n\ge1},$$
a trader.

**(D3) Generation rules.** A system of **generation rules** consists of the schedule $(d_k)$, an
initial stage $D_1$, and total functions, none required to be computable: the proposal rule
$\alpha$, giving $a_k$ from $P_{d_k}$ and $h_k$; a selection rule, giving $s_k$ from everything
generated before step 3 and an outside input $u_k$; an execution rule, giving $x_k$ from $a_k$,
$s_k$, $C_k$ and the earlier starts; a record rule, giving the finite set $E_n$ from everything
generated before step 6 of day $n$, revealed or not, and an outside input $v_n$. The **outside
inputs** are the sequences $(u_k)$, $(v_n)$ and the coins $(c_k)$, with $C_k:=c_k$ where
$s_k=1$ and $C_k:=0$ elsewhere. The forecast schedule is a strictly increasing sequence of
positive integers. On a day that is no forecast day, steps 2 to 5 of (D1) are omitted. Every
generation rule is a total, single-valued function of the objects available at its step and of
its outside input. An **environment** is everything here but $\alpha$. It may be asked:

- (E-a) every $D_n$ is propositionally consistent;
- (E-b) every record atom of episode $k$, the threshold atoms of the losses and of the
  normalised score included, has a literal in $D_{d_{k+\Delta}}$;
- (E-c) the literals of $\mathrm{Prop}$, $\mathrm A$, $\mathrm R$, $\mathrm{In}$, $\mathrm{Run}$,
  $\mathrm{Exec}$ agree with $a_k$, $s_k$, $C_k$, $x_k$ and the schedule;
- (E-d) the selection and the coin are as in `BALANCE.md` (H1) and (H2);
- (E-e) *execution and schedule laws*: a sampled A-start executes the proposal
  ($s_kC_k=1\Rightarrow x_k=a_k$); the reference slot runs, and the proposal is not executed,
  at a sampled R-start ($s_k(1-C_k)=1\Rightarrow x_k=0$) and at every later episode of a
  stretch of either kind; only an eligible episode is selected ($s_k\le e_k$: outside every
  stretch, with $a_k\ne0$), so no sampled A-start has the reference slot as proposal.

(E-c) says the record is accurate; it does not say what is executed. (E-e) is a condition on
the execution and selection rules, and accurate recording does not give it: a rule that
executes another slot at a sampled A-start and records that truthfully meets (E-c).

Under (E-a) and (E-b) each record atom has exactly one literal in $\bigcup_nD_n$: a stage
containing both would be inconsistent. Consistency does not make an atom mean what its name
says: a consistent record may hold the literal of the atom named "$L>1/2$" while the loss is
$0$.

**(D4) The coupled run.** Given $\Lambda:\mathcal O\to\{\text{belief states}\}$, generation
rules and a fixed realisation of the outside inputs, the **coupled run** is defined by recursion
on (day, step) in the order of (D1), with $P_n=\Lambda(D_{\le n})$.

## 2. The theorem

**Theorem E1′.** There is a total computable function $\Lambda$ from $\mathcal O$ to belief
states such that:

- **(a)** for every infinite stage sequence $D$, with $P_n:=\Lambda(D_{\le n})$ for all $n$, and
  every $k\ge1$, the realised trader $T^k[D,P]$ does not exploit $P$ relative to $D$;
- **(b)** for every system of generation rules and every fixed realisation of the outside
  inputs, the recursion of (D4) defines exactly one run; its stages form a stage sequence; and
  no trader of $\mathcal C$, realised along the run, exploits the run's prices relative to the
  run's stages.

(a) is about every stage sequence, so (b) holds along every realisation and for rules that react
to the prices and the proposals. Neither uses (E-a) to (E-d). **Consistency is what makes the
conclusion say something:** if some $D_n$ is inconsistent, $\mathcal{PC}(D_m)=\emptyset$ for
$m\ge n$, the set in the definition of exploitation is finite, and no trader exploits anything.
The forecasting guarantees need (E-a).

$\Lambda$ is computable as a function of the finite input $D_{\le n}$. For a stage sequence that
no program computes, $n\mapsto P_n$ need not be a computable sequence. The theorem does not say
that the market is a logical inductor in the library's sense (`IsLogicalInductor` asks
`ComputableDeductiveProcess`), says nothing about a trader outside $\mathcal C$, and carries no
probability: measurability is added where `BALANCE.md` needs it (§4.7).

## 3. The proof

### 3.0 The construction

Fix an observation $(D_{\le n},Q_{<n})$; it determines $(D_{\le i},Q_{<i})$ for $i\le n$. For
$k\le n$ put
$$S^k_i:=T^k_i(D_{\le i},Q_{<i})\ \ (k\le i\le n),\qquad S^k_i:=0\ \ (i<k),$$
and, with $v$ standing for the prices of day $n$, the holdings
$H^k_m:=\sum_{i\le m}S^k_i(Q_{\le i})$ for $m<n$ and $H^k_n(v):=H^k_{n-1}+S^k_n(Q_{<n},v)$. For
an integer $b\ge1$ the **budget multiplier** $\lambda^{b,k}_n(v)$ is:

- $0$, if $\mathbb W(H^k_m)\le-b$ for some $m<n$ and $\mathbb W\in\mathcal{PC}(D_m)$;
- otherwise
  $\inf_{\mathbb W\in\mathcal{PC}(D_n)}\bigl[\max\bigl(1,\ -\mathbb W(S^k_n(Q_{<n},v))\big/\bigl(b+\mathbb W(H^k_{n-1})\bigr)\bigr)\bigr]^{-1}$,
  the infimum of the empty set read as $1$.

$B^{b,k}_n:=\lambda^{b,k}_n\cdot S^k_n$. This is the paper's Budgeter (5.2.1; library
`BudgeterAt`, with the empty infimum as in `EF.listMin`). With $C_n$ the least integer strictly
above the maximum, $C_n:=1+\bigl\lfloor\max_{k\le n}\sum_{i\le n}\lVert S^k_i\rVert\bigr\rfloor$,
$$F_n(D_{\le n},Q_{<n}):=\sum_{k\le n}\Bigl(\sum_{b=1}^{C_n}2^{-k-b}\lambda^{b,k}_n+2^{-k-C_n}\Bigr)S^k_n,\tag{F}$$
the paper's trading firm (5.3.2; library `TradingFirmAt`, for its own enumeration only). Let
$R_n$ be the finite set of sentences that some $S^k_n$, $k\le n$, trades or whose day-$n$ price
it reads. $\Lambda(D_{\le n})$ is the first point $v$ in the search order of (C) over
$[0,1]^{R_n}$ with
$$\max_{\mathbb W:R_n\to\{0,1\}}\ \mathbb W\bigl(F_n(D_{\le n},Q_{<n})(v)\bigr)\le2^{-n},\qquad Q_m:=\Lambda(D_{\le m}),\tag{S}$$
extended by $0$ outside $R_n$; the recursion is on $n$. This is the paper's 5.1.2 and 5.4.1
(library `MarketMaker`, `liaStates`) with the strategies and the stages read from the
observation.

### 3.1 (ii) Budgeting

**Lemma B (the budget, for any nested stages).** Let $D$ be a stage sequence, $P$ a sequence of
belief states, $S$ a trader, $H_m:=\sum_{i\le m}S_i(P)$, $b\ge1$ an integer, and $\lambda_n$ the
budget multipliers defined as above from $S$, $P$ and $D$. Then:

1. every $\lambda_n$ is defined and lies in $[0,1]$;
2. if $\mathbb W(H_m)>-b$ for all $m\le n$ and $\mathbb W\in\mathcal{PC}(D_m)$, then
   $\lambda_i=1$ for $i\le n$;
3. for every $n$ and $\mathbb W\in\mathcal{PC}(D_n)$:
   $\mathbb W\bigl(\sum_{i\le n}\lambda_iS_i(P)\bigr)\ge-b$;
4. if $S$ exploits $P$ relative to $D$, then for some $b$ so does $(\lambda_nS_n)_n$.

*Proof.* Let $\tau$ be the first day $m$ with $\mathbb W(H_m)\le-b$ for some
$\mathbb W\in\mathcal{PC}(D_m)$, if there is one.

*Days $n<\tau$, or all days if there is no $\tau$.* The first clause fails. For
$\mathbb W\in\mathcal{PC}(D_n)\subseteq\mathcal{PC}(D_{n-1})$ the denominator
$b+\mathbb W(H_{n-1})$ is positive ($H_0=0$; for $n>1$ because $n-1<\tau$), and
$\mathbb W(H_n)>-b$ says $-\mathbb W(S_n)<b+\mathbb W(H_{n-1})$, so the bracket is $1$. Hence
$\lambda_n=1$. This is 2.

*Day $\tau$.* The first clause still fails and the denominators are positive as before, so
$\lambda_\tau$ is defined, and it lies in $(0,1]$: the stage, the trade and the earlier holdings
involve finitely many atoms, so the infimum is a minimum of finitely many positive numbers (the
finite scan below), or $1$ when no world is consistent. Fix $\mathbb W\in\mathcal{PC}(D_\tau)$ and put
$c:=b+\mathbb W(H_{\tau-1})>0$. If $\mathbb W(S_\tau)\ge0$ then
$\mathbb W(H_{\tau-1})+\lambda_\tau\mathbb W(S_\tau)>-b$. Otherwise
$\lambda_\tau\le[\max(1,-\mathbb W(S_\tau)/c)]^{-1}$ gives
$\lambda_\tau\cdot(-\mathbb W(S_\tau))\le c$, that is
$\mathbb W(H_{\tau-1})+\lambda_\tau\mathbb W(S_\tau)\ge-b$. The earlier multipliers are $1$, so
this is 3 at $n=\tau$.

*Days $n>\tau$.* The first clause holds with $m=\tau$, so $\lambda_n=0$ and the budgeted
holdings are those of day $\tau$. $\mathcal{PC}(D_n)\subseteq\mathcal{PC}(D_\tau)$, so the bound
of day $\tau$ persists. With the days before $\tau$, where the budgeted holdings are $H_n$ and
$\mathbb W(H_n)>-b$, this is 3; and 1 has been shown on the way.

*4.* Let $L$ be a lower bound of the set of plausible values of $S$ and $b$ an integer with
$-b<L$. There is no $\tau$, so by 2 the budgeted trader is $S$. $\square$

The proof uses of $D$ that its members are sets of sentences and that they are nested; an
inconsistent stage has $\mathcal{PC}=\emptyset$ and every step stands. It uses nothing of $S$
and $P$. The denominator may use the raw holdings $H_{n-1}$ because before $\tau$ the budgeted
holdings are the raw ones. (Paper: Lemma 5.2.2, for a computable process; library
`BudgeterAt_value_eq_of_safe`, `budgetedTrader_netWorth_floor`, `exists_budgetedTrader_exploits`
in `Construction/Budgeter.lean`, each for an arbitrary `DeductiveProcess` and `Trader`.)

**The finite scan.** Let $A$ be the finite set of atoms occurring in $D_n$, in the sentences of
$S^k_n$ and in the sentences of $S^k_i$, $i<n$ (the support of the earlier holdings). The values
$\mathbb W(S^k_n)$ and $\mathbb W(H^k_{n-1})$ depend on $\mathbb W$ through its restriction to
$A$, and a truth assignment on $A$ extends to a world of $\mathcal{PC}(D_n)$ exactly when it
makes every sentence of $D_n$ true. So the infimum is a minimum over the finitely many
assignments on $A$ satisfying $D_n$, each denominator is a positive rational computed from the
observation, and the first clause is the same scan for each $m<n$. Hence
$\lambda^{b,k}_n(v)$ is continuous in $v$, and at rational $v$ is a rational computed exactly.
No stage later than $D_n$ is read. This is truth-table evaluation of propositional formulas and
decides no first-order question.

**Lemma 2 (a budget holds under every continuation).** Let $D_{\le n}$, $P_{\le n}$ and
strategies $S_{\le n}$ be given, with multipliers $\lambda_i$, $i\le n$. For every stage
sequence $D'$ with $D'_m=D_m$ for $m\le n$, every $n'\ge n$ and every
$\mathbb W\in\mathcal{PC}(D'_{n'})$: $\ \mathbb W(\sum_{i\le n}\lambda_iS_i(P_{\le i}))\ge-b$.

*Proof.* $\lambda_i$ for $i\le n$ reads only $D_{\le i}$, $P_{\le i}$ and $S_{\le i}$, so it is
the same under $D'$. $\mathcal{PC}(D'_{n'})\subseteq\mathcal{PC}(D_n)$. Lemma B, 3, at day $n$.
$\square$

The lemma is about holdings already acquired and continuations that keep the given prefix; it
compares no histories with different past prices or trades.

### 3.2 (iii) The firm

By (N), $|\mathbb W(H^k_m)|\le\sum_{i\le n}\lVert S^k_i\rVert<C_n$ for every $m\le n$, every
world and every $v\in[0,1]^{R_n}$. So for $b\ge C_n$ the hypothesis of Lemma B, 2 holds whatever
$v$ is, $\lambda^{b,k}_n(v)=1$, and
$$\sum_{b\ge1}2^{-k-b}\lambda^{b,k}_n=\sum_{b=1}^{C_n}2^{-k-b}\lambda^{b,k}_n+2^{-k-C_n}:$$
(F) is the infinite combination $\sum_{k\le n}\sum_{b\ge1}2^{-k-b}B^{b,k}_n$, written as a
finite one. Its coefficient on each sentence is a finite sum of products of the multipliers and
the features of the $S^k_n$: a function of $v\in[0,1]^{R_n}$ that is continuous and, at rational
$v$, a rational computed exactly. $C_n$ is computed from syntax by $\beta$. The strategies
$S^k_i$, $i\le n$, are obtained by running the clocked machines on the observations of the days
$i\le n$, which the day's observation contains. (Paper: 5.3.2; library `Strategy.absBound`,
`tradingFirmCutoff`, `tradingFirmWeight`.)

### 3.3 (i) Price selection

**Lemma P.** Let $R$ be a finite set of sentences and, for $\phi\in R$, $a_\phi:[0,1]^R\to\mathbb R$
continuous. Write $g(v):=\max_{\mathbb W:R\to\{0,1\}}\sum_{\phi\in R}a_\phi(v)(\mathbb W(\phi)-v_\phi)$.

1. There is $v^\ast\in[0,1]^R$ with $g(v^\ast)\le0$.
2. For every $\epsilon>0$ there is a rational point $v$ of $[0,1]^R$ with $g(v)\le\epsilon$.

*Proof.* 1. The map $v\mapsto\bigl(\min(1,\max(0,v_\phi+a_\phi(v)))\bigr)_{\phi\in R}$ is a
continuous map of the cube to itself and has a fixed point $v^\ast$ by Brouwer's theorem. At
it, $a_\phi(v^\ast)>0$ forces $v^\ast_\phi=1$ and $a_\phi(v^\ast)<0$ forces $v^\ast_\phi=0$. So
for every $\mathbb W:R\to\{0,1\}$ each term $a_\phi(v^\ast)(\mathbb W(\phi)-v^\ast_\phi)$ is at
most $0$. No consistency of $\mathbb W$ is used. 2. $g$ is a maximum of finitely many continuous
functions, so $\{g<\epsilon\}$ is open in the cube and contains $v^\ast$; the rational points
are dense. $\square$

Apply it to $R_n$ and the coefficients of $F_n(D_{\le n},Q_{<n})$, zero on a sentence that is
read and not traded. By §3.2, $g$ is computed exactly at rational points, so the search (S)
tests each point by a finite computation and, by Lemma P, stops. Along any stage sequence $D$,
with $\bar F_n:=F_n(D_{\le n},P_{<n})$:
$$\mathbb W\bigl(\bar F_n(P_{\le n})\bigr)\le2^{-n}\quad\text{for every }n\text{ and every world }\mathbb W,\tag{1}$$
since the value depends on $\mathbb W$ through its restriction to the traded sentences. The
continuity used is in the prices of day $n$ with the observation fixed; a trader's dependence
on the record and on earlier prices may be discontinuous. (Paper: 5.1.1 to 5.1.3; library
`fixed_point_lemma`, `MarketMaker_worldValue_le`, `marketMaker_not_exploited`.)

### 3.4 (iv) No trader of the class exploits

Fix an infinite stage sequence $D$, $P_n=\Lambda(D_{\le n})$, $\bar T^k:=T^k[D,P]$, and
$\bar S^k$ the trader $\bar T^k$ with its strategies before day $k$ replaced by $0$.

**Lemma 1 (agreement along the run).** For every $n$:

- (a) the strategies $S^k_i$ that the construction computes on day $n$ from
  $(D_{\le n},P_{<n})$ are $\bar S^k_i$, $i\le n$;
- (b) $\lambda^{b,k}_n(P_n)$ is the multiplier $\bar\lambda^{b,k}_n$ of Lemma B for the trader
  $\bar S^k$, the prices $P$ and the stages $D$;
- (c) for every world $\mathbb W$,
  $$\mathbb W\Bigl(\sum_{i\le n}\bar F_i(P_{\le i})\Bigr)=\sum_{k\le n}\sum_{b\ge1}2^{-k-b}\,\mathbb W\Bigl(\sum_{i\le n}\bar\lambda^{b,k}_i\bar S^k_i(P_{\le i})\Bigr),$$
  the series converging absolutely.

*Proof.* (a) The observation of day $i$ is the restriction of that of day $n$, and
$\bar T^k_i=T^k_i(D_{\le i},P_{<i})$ by definition. (b) The two definitions read the same
strategies, prices and stages. (c) By §3.2, for each $i\le n$,
$\bar F_i(P_{\le i})=\sum_{k\le i}\sum_{b\ge1}2^{-k-b}\bar\lambda^{b,k}_i\bar S^k_i(P_{\le i})$,
and $\bar S^k_i=0$ for $k>i$. The multipliers lie in $[0,1]$, so by (N) the terms are bounded in
absolute value by $2^{-k-b}\lVert\bar S^k_i\rVert$; the pairs $(i,k)$ are finitely many, so the
triple sum converges absolutely and may be summed over $i$ first. $\square$

The lemma compares values along the one run. It does not say that the expressions built here
are, as syntax or on other price histories, those of the paper.

Suppose $\bar T^k$ exploits $P$ relative to $D$.

1. *The gated trader exploits.* For every $n$ and world,
   $\bigl|\mathbb W(\sum_{i\le n}\bar S^k_i(P))-\mathbb W(\sum_{i\le n}\bar T^k_i(P))\bigr|\le\sum_{i<k}\lVert\bar T^k_i\rVert$
   by (N): one finite number. Boundedness below and unboundedness above are kept.
2. *Some budgeted version is the gated trader.* Lemma B, 4: there is $b$ with
   $\bar\lambda^{b,k}_n=1$ for all $n$.
3. *The firm's plausible values are unbounded above.* Fix $n\ge k$ and
   $\mathbb W\in\mathcal{PC}(D_n)$. In Lemma 1 (c) the term $(k,b)$ is
   $2^{-k-b}\,\mathbb W(\sum_{i\le n}\bar S^k_i(P))$, and by Lemma B, 3 every other term
   $(k',b')$ is at least $-2^{-k'-b'}b'$. So
   $$\mathbb W\Bigl(\sum_{i\le n}\bar F_i(P)\Bigr)\ \ge\ 2^{-k-b}\,\mathbb W\Bigl(\sum_{i\le n}\bar S^k_i(P)\Bigr)-\sum_{k'\ge1}\sum_{b'\ge1}2^{-k'-b'}b',$$
   and the double sum is $\bigl(\sum_{k'}2^{-k'}\bigr)\bigl(\sum_{b'}b'2^{-b'}\bigr)=1\cdot2$. By
   step 1 the right-hand side is unbounded above over $n$ and $\mathbb W\in\mathcal{PC}(D_n)$.
4. *They are bounded above.* By (1), $\mathbb W(\sum_{i\le n}\bar F_i(P))\le\sum_{i\le n}2^{-i}<1$
   for every $n$ and every world.

Contradiction; this proves (a). Every inequality is for the one pair $(D,P)$ and holds for each
$n$ and each $\mathbb W\in\mathcal{PC}(D_n)$ separately; $D$ enters through the sets
$\mathcal{PC}(D_n)$ and their nesting only. The argument uses of the sequence
$(\bar T^k)_k$ that the exploiting trader has an index, enters the firm after finitely many
days, and that the weights have a finite weighted budget; the run is constructed first and the
sequence is frozen afterwards to prove a property of it. That the firm can be *computed* needs
more: the strategies of the day are obtained by clocked simulation from the finite observation
(§3.5). "Exploits" is a property of the realised strategies on the realised prices and stages,
and says nothing of what the same machine would do on another history. (Paper: proofs of 5.3.3
and 5.4.2, for the paper's enumeration and a computable process; library
`Trader.Exploits.gate`, `tradingFirmTrader_residual_floor`, `lia_no_efficient_trader_exploits`.
No Lean declaration covers a sequence of traders that depends on the path.)

### 3.5 Computability of $\Lambda$, and (b)

$\Lambda$ is defined on every member of $\mathcal O$ by recursion on its length, and each step
is a terminating computation on the finite input under (C): simulate $M_k$, $k\le i\le n$, for
$f_k(i)$ steps, answering queries from $D_{\le i}$ and the recomputed $Q_{<i}$, charging and
interrupting as declared; validate the outputs; compute $C_n$ by $\beta$; build (F), each
multiplier by the finite scan of §3.1; run the search (S), which stops by Lemma P. No oracle for
anything not yet revealed is used, and no bound on the running time is claimed. A long oracle
answer is no obstacle to the market, whose time is unbounded; it matters to which traders are
in $\mathcal C$. This is a proof at the level of an explicit terminating procedure in a definite
effective model, and is formalised against no machine model.

*(b).* By induction on (day, step). Suppose everything before step 1 of day $n$ is defined, and
with it $D_{\le n}$. Step 1: $P_n=\Lambda(D_{\le n})$. Step 2: $h_k$ is the set of record
literals in $D_{d_k}$ and $a_k=\alpha(P_{d_k},h_k)$. Step 3: $s_k$ by the selection rule and
$u_k$. Step 4: $C_k=c_k$ or $0$. Step 5: $x_k$ by the execution rule. Step 6: $E_n$ by the
record rule and $v_n$; $D_{n+1}=D_n\cup E_n$ is finite and contains $D_n$. Each rule is total,
so each object exists and is unique, and the stages form a stage sequence, to which (a)
applies. $\square$

**Remark (traders that read no record).** For the library's class `EfficientlyComputable`, whose
traders see only the day, the corresponding statement follows from declarations of the library
and a short argument that is not itself in Lean: `lia_no_efficient_trader_exploits` holds for
every `DeductiveProcess`, and `liaStates DP n` depends on `DP` only through the stages up to
day $n$ (`exists_liaPrefixFromStagesAtFuel`, `liaPrefixFromStagesAtFuel_sound`,
`liaStatePrefix_eq_ofFn` in `Construction/LIAComputation.lean`). The test traders of §5 are not
in that class.

## 4. The seven checks

The representation's list under E1′, in its numbering.

1. *The enumeration and its syntactic guarantees.* (C) and (D2): each index is total by the
   clock and the fallback, and its output is an $n$-strategy by validation. The class is by
   definition the set of indices. (Paper: Proposition 5.3.1; library `enumeratedTrader`,
   `strategyOfTokens`.)
2. *Continuity in the current prices, the observation fixed.* §3.1 to §3.3: with the observation
   fixed, $S^k_n$, the multipliers and $F_n$ are continuous in the prices of day $n$, and that
   is the only continuity the fixed point uses.
3. *Budgeting uses only the revealed process, and stays valid under any continuation.* §3.1:
   the scan reads $D_1,\dots,D_n$; Lemma B; Lemma 2.
4. *Price selection uses no future entry.* §3.0: $\Lambda$ is defined by recursion on the length
   of its argument, so two stage sequences that agree through day $n$ have the same prices
   through day $n$.
5. *The resource convention.* (C). Time: $f(n)$ steps on input $1^n$. Record access is by
   query, so no bound on the size of $D_n$ is needed. Output size is at most $f(n)$. A trader of
   $\mathcal C$ may compute on earlier prices within its clock; the test-trader implementations
   of §5 evaluate no price and no settled wealth, and emit features for the market to evaluate.
   Sentence generation, mesh and day indexing are conditions on particular traders (§5).
6. *The order of generation within a day.* (D1), (D3), and the induction of §3.5 (b). The stage
   the traders and the budget scan see on day $n$, the stage that defines the worlds of day $n$
   in exploitation, and the stage the test traders' settlement refers to are the same set
   $D_n$, fixed before the prices of day $n$.
7. *Measurability.* **Lemma 3.** In the coupled run, $P_n$ is a function of $D_{\le n}$, and
   $h_k$, $a_k$, the estimates $g_k(x)$ and the forecasts $\hat\ell_{k,i}(x)$ are functions of
   $D_{\le d_k}$. Consequently, on any probability space on which each $D_{\le n}$ is a random
   element of the countable set $\mathcal O$ with all its subsets measurable, they are
   measurable with respect to $\sigma(D_{\le d_k})$. *Proof.* $P_n=\Lambda(D_{\le n})$; $h_k$ is
   read off $D_{d_k}$; the estimates and forecasts are the representation's functions of
   $P_{d_k}$; $a_k=\alpha(P_{d_k},h_k)$. A function on a countable set with the discrete
   $\sigma$-algebra is measurable. $\square$ A randomised tie-break of $\alpha$ is an outside
   input drawn before step 3, and the conclusion stands with $\sigma(D_{\le d_k})$ enlarged by
   it. The lemma says these are functions of the prefix; that they are the library's forecasts
   is §6.

## 5. The test traders are in the class

In this section days are the library's, from $0$: the machine's day-$n$ strategy is the Lean
strategy of day $n$, and the stage it reads is `DP.D n`.

The test traders are, for a family `T : TBet` of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, a side `up`, an account
`j < T.lag + 1` and a rational `ε`, the traders `(T.acct up j).trader ε`. Such a trader trades
nothing on a day that is no forecast day `T.d k`, and nothing when `k % (T.lag + 1) ≠ j`. On day
`T.d k` with `k % (T.lag + 1) = j` its trades are, for each entry `(c, σ, ·)` of
`T.units up k (T.mesh k)`, the pair `(mul (mul (const ε) w) c, σ)` with `w = eWealth ε k`
(`Acct.trades`, `scaled`). `units` has `2 · T.mesh k` entries; a coefficient `c` is built from
`eGt` and `eFc` of `CalledOffBet.lean`, has at most $38$ nodes, and its leaves are the constants
`1 / T.mesh k`, `T.η k`, `(T.η k)⁻¹`, $0$, $\pm1$ and the day-`T.d k` prices of `T.ψ k` and
`T.φ k t ⋏ T.ψ k`. `eWealth ε k` is `const 1` multiplied, for each $k'<k$ in turn, by
`add (const 1) (mul (const ε) (eVal (T.d k') U))`, where `U` is the account's unit list of
episode $k'$: `T.units up k' (T.mesh k')` when $k'\equiv j$, empty otherwise. `eVal` adds, per
entry `(c, σ, v)`, the term `mul c (const (qi v) − price σ (T.d k'))`: the realised truth value
`v` enters as the constant $0$ or $1$. The truth values are `T.r k'` for `T.ψ k'` and
`T.y k' t && T.r k'` for `T.φ k' t ⋏ T.ψ k'`. The truth values of episode $k$ itself do not
occur in the trades of day `T.d k`.

**The data and the hypotheses.** A family's **fixed data** are `d`, `mesh`, `ψ`, `φ`, `η`,
`lag`: everything of a `TBet` but `r` and `y`. Three structural facts are part of the fixed
data, each by a declaration of the file:

- (S1) the forecast days are strictly increasing (`TBet.d_strictMono`, a field);
- (S2) account `j` bets at the episodes $k\equiv j\pmod{L+1}$, $L=$ `lag` (`TBet.acct`), so
  $k'<k,\ k'\equiv k\pmod{L+1}\ \Rightarrow\ k'+L+1\le k$ (`spaced`);
- (S3) the wealth expression of episode $k+1$ contains that of episode $k$ once, multiplied by
  one factor built from the unit list of episode $k$ (`Acct.eWealth`).

The **designated atoms** of episode $k$ are the atoms occurring in `ψ k` or in `φ k t`,
`t < mesh k`.

- (R1) *Forecast-day decoding.* From $n$ in unary, whether $n=$ `d k` for some $k$, and that
  $k$, are computable in time polynomial in $n$.
- (R2) *Meshes and parameters.* `mesh k` and `η k` are computable from $k$ in time polynomial
  in `d k`, and `mesh k` $\le q($`d k`$)$ for a polynomial $q$. The bound is in the day on which
  the mesh is used: for a family whose mesh at $k$ is the loss mesh $M_{k+s}$ of a later
  episode, it asks $M_{k+s}\le q(d_k)$, which $M_{k+s}\le q(d_{k+s})$ does not give.
- (R3) *Sentences.* `ψ k` and `φ k t`, `t < mesh k`, are computable from $(k,t)$ in time
  polynomial in `d k`. A sentence is a propositional formula, so its truth value under an
  assignment to its atoms is computed in time linear in its length.
- (R4) *Stable and timely literals.* A stage sequence $D$ is **admissible** for the family if
  there is a truth assignment $\nu$, defined on the union over $k$ of the designated atoms of
  episode $k$, such that, for every $k$ and every designated atom $\alpha$ of episode $k$, the
  literal of $\alpha$ that is true under $\nu$ is in `DP.D (d (k + lag + 1))` and the opposite
  literal is in no stage.

For an admissible $D$, $\nu$ is unique on that union; `T_D` is the `TBet` with the fixed data and
`r k` $:=\nu($`ψ k`$)$, `y k t` $:=\nu($`φ k t`$)$, and $\tau_D:=$ `(T_D.acct up j).trader ε`.
Under (E-a) and (E-b) with the lags of the table below, the run's stage sequence is admissible.

**Proposition 4.** Let the fixed data of a family satisfy (R1) to (R3), and fix `up`,
`j < lag + 1` and a rational `ε`. There is an index $\kappa$, that is, one clocked record-query
machine, depending on neither the stages nor the prices, such that for every stage sequence $D$
admissible for the family and every sequence $P$ of belief states,
$$T^\kappa[D,P]=\tau_D .$$

*Proof.* **The emitter.** Intermediate expressions are built on work tapes; only the final
strategy of step 4 is written to the output tape, and "the empty list" below is the empty
output. On day $n$:

0. Run the decoder of (R1) on every day $m\le n$ and keep the table of the forecast days
   `d k'` $\le n$ with their indices. (R1) gives the index from the day, not the day from the
   index; by (S1) the table lists `d 0`, …, `d k` in order when $n=$ `d k`.
1. If $n$ is no forecast day, or $n=$ `d k` with `k % (lag + 1) ≠ j`, output the empty list and
   halt.
2. For $k'=0,\dots,k-1$ with $k'\equiv j$: compute `mesh k'` and `η k'` (R2); for
   $t<$ `mesh k'` compute `ψ k'` and `φ k' t` (R3); for each atom $\alpha$ occurring in them ask
   "is $\alpha\in$ `DP.D n`?" and "is $\neg\alpha\in$ `DP.D n`?"; if the answers are not exactly
   one yes, output the empty list and halt; otherwise evaluate `r k'` and `y k' t`. Build the
   list `units up k' (mesh k')`, pair by pair, and from it the feature `eVal (d k') (·)`, the
   day `d k'` read from the table. For $k'\not\equiv j$ the feature is `const 0`.
3. Build `w`, starting from `const 1` and wrapping once per $k'<k$ (S3).
4. Compute `mesh k`, `η k`, `ψ k`, `φ k t`; for each entry of `units up k (mesh k)` write the
   pair `(mul (mul (const ε) w) c, σ)` to the output.

**It emits $\tau_D$.** For $k'\equiv j$, $k'<k$: by (S2) $k'\le k-$ `lag` $-1$, so by (S1)
`DP.D (d (k' + lag + 1))` $\subseteq$ `DP.D (d k)`, the stage read. By (R4) the true literal of
each designated atom of episode $k'$ is in it and the opposite literal is not, so step 2 reads
$\nu$, does not halt early, and computes `T_D.r k'` and `T_D.y k' t`. Steps 2 to 4 are the
recursions `units`, `eVal`, `eWealth` and `scaled` in the same data, so the list written is
`(T_D.acct up j).trades ε k`, and on the other days the empty list, as `Acct.trader` gives
(`strat_at`, `strat_off`). The machine asks no price, so the output is the same for every $P$.

**Rank.** Every price leaf written on day `d k` is `price σ (d k'')` with $k''\le k$, a day at
most `d k` since `d` is increasing (`Acct.rank_trades`): the output passes validation. The
price leaves of `w` are of the days `d k'`, $k'<k$, strictly earlier than the trading day, and
its truth-value constants are of episodes $k'\le k-$ `lag` $-1$, read from the stage of the
trading day.

**Bounds.** Put $n=$ `d k`; $k\le n$ (`Acct.le_d`). Take $q$ nondecreasing and let $p$ be a
nondecreasing polynomial bounding the times in (R2) and (R3), so that for every $k'\le k$:
`mesh k'` $\le q(n)$, and the sentences of episode $k'$ and the numerators and denominators of
`η k'` and its inverse have encoded length at most $p(n)$.

- *Leaves.* A constant is `ε`, $0$, $\pm1$, `1 / mesh k'`, `η k'` or its inverse; a price leaf
  is a sentence of some episode $k'\le k$ and a day index at most $n$. Every leaf has encoded
  length at most $\ell(n):=p(n)+2\log_2(q(n)+1)+\log_2(n+1)+|\varepsilon|+c$, $c$ an absolute
  constant.
- *Nodes.* A unit coefficient has at most $38$. `eVal` of a list of $2m$ entries has at most
  $90m+1$: per entry the coefficient and $7$ more. `eWealth ε k` has at most
  $w(n):=1+n\,(90\,q(n)+6)$: per $k'$ the `eVal` and $5$ more. A trade's coefficient has at most
  $w(n)+41$. The strategy has at most $2q(n)$ entries.
- *Encoded output.* At most $2q(n)\bigl((w(n)+41)(\ell(n)+c)+p(n)\bigr)$, a polynomial in $n$;
  the repeated copy of `w` in every entry is counted.
- *Query cost.* At most $n\,(q(n)+1)$ sentences are evaluated, each with at most $p(n)$ atom
  occurrences, two queries per occurrence, each of cost at most $p(n)+\log_2(n+1)+c$: a
  polynomial.
- *Work.* The preprocessing of step 0: $n+1$ runs of the decoder (R1), each polynomial in its
  day $m\le n$, and a table of at most $n+1$ entries; at most $n\,(q(n)+1)+q(n)+1$ computations
  of (R2) and (R3), each within $p(n)$; formula evaluation, linear; building the intermediate
  expressions and writing the output, linear in their lengths up to the polynomial overhead of
  the machine model. A polynomial.

A clock of (C) lies above the sum, and the machine with that clock is the index $\kappa$. The
clock is chosen from the fixed data alone; on an observation that is not admissible the same
bounded loops run or the machine halts early. $\square$

Every bound closes at the polynomial level, and that is all the proposition uses: the constants
$38$, $90$ and the entry count are a claim about the library's definitions that requires
inspection (`run.py` recomputes them on small cases, `ex.nodes`; neither outside reading could
see the definitions). The proposition is membership in the class $\mathcal C$ of (D2) under the
encoding conventions of (C). Not
checked: that the same emitter meets a polynomial bound in the library's own strategy encoding
(`strategyOfOutput`, through `unRpn` and `undigitize`), which the theorem here does not use; a
polynomial-time translation from the tree encoding would give it. Each family has its own
schedule `d` in the proposition, so families with separate forecast days are covered family by
family.

**The families of the representation**, with forecast days $d_k$ and loss mesh $M_k$:

| family | condition `ψ k` | thresholds `φ k t`, `t <` mesh | mesh at $k$ | literals needed by day | lag |
|---|---|---|---|---|---|
| `bS x` | $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$ | the atom "$\tilde S_k>t/M_k$" | $M_k$ | $d_{k+\Delta}$ | $\Delta-1$ |
| `bA (j,s) x` | $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |
| `bR (j,s)` | $\mathrm R_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |

(R1) holds for them when $n\mapsto$ "is $n$ some $d_k$, and which" is computable in time
polynomial in $n$. Each family uses a finite collection of fixed shifts $s\le H$; a shift that
grew with the episode would need bounds uniform in that further input, and is not covered. For
(R2) and (R3), for each shift $s$ a family uses, the mesh $M_{k+s}$, the
rational parameters and the formulas of the family at $k$ must be computable from the family's
episode input in time polynomial in its trading day $d_k$, with their encoded lengths and the
mesh bounded by polynomials in $d_k$. A bound on the size of $M_{k+s}$ together with an
algorithm polynomial in the later day $d_{k+s}$ does not give this: where forecast days grow
faster than every polynomial, time polynomial in $d_{k+s}$ is not time polynomial in $d_k$, and
one output bit can be that expensive. Alternatively, algorithms with running time polynomial in
$d_{k+s}$ suffice when, for every shift $s$ used, there is a polynomial $r_s$ with
$d_{k+s}\le r_s(d_k)$. The example $d_k=3k$, $M_k=k+1$, $\eta_k=2^{-k}$ meets the condition
($d_{k+s}=d_k+3s$). A mesh that no program computes, or one above every polynomial in the
trading day, takes the trader out of the proposition. The first row needs threshold atoms of the normalised score
$\tilde S_k$ itself in the record: thresholds of $V_k$ on the grid $t/M_k$ together with $N_k$
do not determine them. The representation's §1 names them.

**The argument covers the families and the rule it was checked for.** Proposition 4 and
Corollary 5 are for the three families of the table and the rule of choosing that maximises one
estimate. A further family (the two exploration families and the weighted test traders of
`USEFULNESS.md`, the gated traders of `TWOINDUCTOR.md`) or another rule of selection (the test
of two estimates, the mixed rule) is covered only after (R1) to (R4), (S1) to (S3) and the order
of generation within a day have been checked for it. Those checks are argued in the documents
named, each for its own family, and are not made here.

## 6. Corollary

**Corollary 5.** Let the coupled run use $\Lambda$ of Theorem E1′, the adviser's rule of the
representation's §1, floors $\eta_k=2^{-k}$, the three families of the table of §5 on the one
forecast schedule $(d_k)$, with $M_k\to\infty$ and (R1) to (R3), and an environment satisfying
(E-a), (E-b), (E-c) and the execution and schedule laws (E-e). Read `mkt` as the run's prices,
`DP` as the run's stages, and the record sequences `P`, `sA`, `sR`, `a`, `V`, `N`, `L`, `r`, `y`
off the record: `P k` is $\mathrm{Exec}_k$ (the proposal of episode $k$ is executed), `sA k` is
$s_kC_k=1$, `sR k` is $s_k(1-C_k)=1$.

**The laws `Learner` asks of execution**, read from its fields:

| field | statement | from |
|---|---|---|
| `sA_runs : ∀ k, sA k = true → P k = true` | every sampled A-start executes the proposal | (E-e) |
| `sR_ref : ∀ k, sR k = true → P k = false` | at a sampled R-start the proposal is not executed: the reference slot runs | (E-e) |
| `sA_ne : ∀ k, sA k = true → a k ≠ ref` | no sampled A-start has the reference slot as proposal | (E-e), eligibility |
| `bS_r`, `bA_r`, `bR_r` | the conditions of the three families are realised exactly on "executed and proposal `x`", "sampled A-start and proposal `x`", "sampled R-start" | (E-c), with the three rows above |

`Learner` has no field about what runs inside a stretch after its start. The stretch laws of
(E-e) are what makes a loss read at a later lag `L j (k + s)` the loss of the stretch started
at `k`, which is the representation's reading of T1's third inequality and no hypothesis of the
Lean theorem.

**The record event.** $G_{\rm rec}$ is the event that the numerical ranges hold (`V_le_one`,
`V_ge`, `N_le`, `L_range`) and that every threshold atom of a loss and of the normalised score
has the truth value its name says (`bS_reads`, `bA_reads`, `bR_reads`). It does not follow from
(E-a), (E-b), (E-c).

*Sure part.* Along every such run:

| field or hypothesis | why |
|---|---|
| `price_nonneg`, `floor_summable` of `hS`, `hA`, `hR` | belief states take values in $[0,1]$; $\sum_k2^{-k}\le2$ |
| `settled`, `consistent` of `hS`, `hA`, `hR` | (E-b) with the lags of §5, and (E-a) |
| `mesh_S`, `mesh_A`, `mesh_R` | $M_k\to\infty$, the same mesh for every slot |
| `neS`, `neA`, `neR` | Theorem E1′ (a) and Proposition 4: by (E-a), (E-b) the stages are admissible, and each test trader is a realised trader of $\mathcal C$ |
| the execution laws of the table above | (E-e) and (E-c) |
| `h1 : B1A`, `h2 : B2` of `T1` | his rule proposes only admissible slots and one within $\varepsilon_k$ of the best admissible by $g_k$ |
| `hα` of `T1`; `hε` when the $\varepsilon_k$ are bounded | $\min(W,\alpha_k)\le W$; a bounded sequence has a finite $\bar\varepsilon$ |

On $G_{\rm rec}$, in addition: the ranges of `V`, `N`, `L` and `bS_reads`, `bA_reads`,
`bR_reads`.

*Almost-sure part.* For each environment that is measurable in the sense of `BALANCE.md` (H0)
and satisfies the conditional fairness (H2), there is a null set $Z$, depending on the
environment, such that on $\{N_n\to\infty\}\setminus Z$: `h4` for every coordinate, and `hA`,
`hR`, `hP` (`BALANCE.md`, Theorem B and its corollary; `hP` uses `sA_runs`). The coordinates are
finitely many, so one $Z$ serves them all. No null set common to all environments is claimed,
and nothing says that $\{N_n\to\infty\}$ has positive probability.

*Together.* Assuming the correspondence below, the three inequalities of `Learner.T1` hold for
the coupled run on
$$G_{\rm rec}\cap\{N_n\to\infty\}\setminus Z .$$
The non-exploitation fields hold on every run; the conclusion is almost sure on an event.

**The correspondence is a claim requiring inspection.** That each field of `Learner` and each
hypothesis of `Learner.T1` is the object of the run named beside it, and that the tables above
list every field, is a reading of the Lean definitions. No machine checks it, and neither
outside reading could: the identifiers were hidden from both. With separate forecast schedules
for the families the sure part's `neS`, `neA`, `neR` stand by Proposition 4; the rest of the
corollary is stated for one schedule.

## 7. Confidence

Classes: *proved here*; *routine by the paper*; *argued, with the gap named*.

| step | class | what it rests on, or the gap |
|---|---|---|
| (i) price selection | proved here | Lemma P: the clipped fixed point, the bound over every Boolean world, a rational point near it. Brouwer's theorem is cited. Needs the firm's coefficients continuous and exactly computable at rational prices (§3.2) |
| (ii) budgeting | proved here | Lemma B by the first violation, for any nested finite stages, consistent or not; Lemma 2; the finite scan over the atoms of the stage, the trade and the earlier holdings |
| (iii) the firm | proved here | the bound $C_n$ computed from syntax by $\beta$ and (N); the tail of the budget sum collapses to one term |
| (iv) no exploitation | proved here | Lemma 1 (agreement of values along the one run), the rearrangement by absolute convergence, $\sum2^{-k-b}b=2$ (`run.py`), and (1). No Lean declaration covers a path-dependent sequence of traders |
| check 1, enumeration | proved here | by definition of the class, total by the clock and the fallback, under the conventions (C) |
| check 2, continuity | proved here | features are continuous; the multipliers are minima of finitely many continuous functions; the observation is fixed during the day |
| check 3, budgeting on the revealed process | proved here | the scan reads no stage after $D_n$; Lemma 2 |
| check 4, no future entry in price selection | proved here | $\Lambda$ is defined by recursion on the length of $D_{\le n}$ |
| check 5, resource convention and computability of $\Lambda$ | proved here, as an explicit terminating procedure | (C) and §3.5. Formalised against no machine model; no time bound for the market |
| check 6, order within a day | proved here | total rules for proposal, selection, execution, history extraction and record; induction on (day, step) |
| check 7, measurability | proved here | Lemma 3; countability of $\mathcal O$ |
| test traders in the class | proved here, under (R1) to (R4) and the structural facts (S1) to (S3) | Proposition 4: the emitter's loops, with polynomial bounds on output, queries and work, and the rank check. The exact node counts and the identity of the emitted list with `Acct.trades` are claims about the library's definitions requiring inspection. In the encoding of (C); the library's own strategy encoding is not checked. A mesh not computable in polynomial time, or not polynomially bounded in the trading day, fails (R2) |
| corollary | argued, with the gap named | the sure part is E1′ (a) with Proposition 4, the execution laws (E-e) and, on $G_{\rm rec}$, the conditions on the record; the almost-sure part is `BALANCE.md`. The gap: the field-by-field correspondence with `Learner` is a claim requiring inspection of the Lean definitions, which nothing checks |

## 8. What this does not establish

- That the market is a logical inductor in the library's sense, or satisfies any property of the
  paper's §4 that is proved from traders outside $\mathcal C$ or from a computable process.
- Anything in Lean. The only kernel-checked existence statement near this one is the Remark of
  §3.5, for traders that read no record, and its gluing step is on paper.
- A time bound for $\Lambda$, or a rate.
- That an environment meeting (E-a) to (E-c), (E-e) and T1's conditions on the record exists; those are
  hypotheses on the world.
- Non-exploitation by traders with more than polynomial time, or with access to anything not
  yet revealed.
- That the paper's lemmas, as worded, cover a process that is not computable. The proofs of §3
  do not use them. The paper labels and library names beside each step, the witness
  implementations and the field identities of §6 are correspondence claims requiring
  inspection, apart from the arguments written out here.

## 9. Sources

The paper, arXiv 1609.03543v5, printed pages 14 to 20 (Definitions 3.0.1 to 3.5.1) and 50 to 57
(§5.1 to §5.4 with their proofs), and the library files `Framework/Foundations.lean`,
`Framework/Criterion.lean`, `Construction/LIA.lean`, `Budgeter.lean`, `TradingFirm.lean`,
`MarketMaker.lean`, `MachineTraderEnumeration.lean`, `LIAComputation.lean` were read first-hand
by the writer of this document's first text (the round's third follow-up); the paper labels and
library names above are from that reading. For the present text the Lean definitions `EF`,
`Strategy`, `Trader.Exploits`, and in `CalledOffBet.lean` and `CalledOffLearner.lean` `eFc`,
`eGt`, `eVal`, `Acct`, `eWealth`, `trades`, `trader`, `TBet`, `pair`, `units`, `acct`, `Learner`
and `Learner.T1` were read again, and the paper was not. Not read: the paper's Appendix A.2
(the grammar of expressible features), its Theorem 3.6.1, §4 and §7.3;
`Construction/Brouwer.lean` and `Construction/LIACompiler.lean`; the library's proofs beyond the
declarations named.
