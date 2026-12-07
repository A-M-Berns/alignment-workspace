# Request

You are asked for a careful *mathematical review* of three proofs on paper. Do not run commands or
read any other file. Identifiers of a formal library are replaced by [ref]; you cannot check
them and are not asked to. "The paper" is Garrabrant, Benson-Tilsen, Critch, Soares and Taylor,
*Logical Induction* (arXiv 1609.03543); rely on your own knowledge of its section 5 (the market
maker, the budgeter, the trading firm, the construction of a logical inductor) and say where you
cannot confirm what a cited lemma states.

**Context.** We study an AI adviser whose beliefs are a market in the sense of the paper. Beside
his logic he reads a *record* of the world revealed over time (what happened, what was run, the
outcomes of an exploration coin he cannot predict). A separate, machine-checked theorem says: if
none of a named family of *test traders* — traders that read the revealed record — exploits his
market, then certain forecasting guarantees hold. What is needed now, and what document 1 claims
to supply, is **existence**: one market algorithm, reading only what has been revealed, that no
trader of a class of record-reading traders exploits, for *every* way the record might unfold,
including records that are not computable (a genuinely random coin) and that react to his own
prices and conduct. An earlier formulation "run the construction with the record as an oracle"
was rejected because an oracle can see the future of the record; the statement here is meant to
be causal. Document 2 proves that a fair outside coin makes two exploration samples comparable.
Document 3 passes from a finite-horizon bound on a catastrophic event (machine-checked
elsewhere) to the unending horizon. The author's standard is "a confident proof on paper", so
please be exacting.

**This is a second reading.** An earlier version of these three documents was reviewed; the
review judged the core construction sound and found that the membership of the test traders in
the class (document 1, section 5) did not follow from its hypotheses, that the budget step
leaned on a lemma assuming what it needed, and several errors in document 3. The documents
below are the repaired texts. No reviewer has read them.

**What we would like from you**

1. *Is document 1 now a confident existence proof?* Check, as if for the first time: the
   conventions (C); Lemma B (the budget property by the first violation), Lemma 2, Lemma P
   (price selection), Lemma 1, step (iv); the computability of the market algorithm; part (b).
2. *Proposition 4 and its proof.* Do the hypotheses (R1)-(R4) suffice? Do the bounds on encoded
   output, query cost and work actually close? Is the rank check right? Is anything assumed
   silently (for instance about how the emitter learns the truth values it needs, or about the
   family table at the end of the section)?
3. *The corollary.* Is its sure / almost-sure split stated correctly, and is what it leaves as
   a gap really the only gap?
4. *Document 2 and document 3.* Are the earlier corrections made correctly, and is anything
   newly wrong?
5. *Verdict.* For each document: no hole in a stated result / a hole (state it and the repair).
   List separately any remaining matters of wording or rigour that do not affect a result.

Where you find a gap, write the statement or argument you would put in its place.

---

# Document 1

# E1′: a market for a causally generated record

**Standing.** Proofs on paper. No machine has checked them. One outside mathematical review
(review 62, [ref]) read an earlier text with identifiers replaced by [ref]; it did not
check the cited paper's exact wording or the library's declarations, and nobody outside has read
the present text, which answers it. Provenance [ref]. Nothing here is a registered claim.
"The paper" is Garrabrant, Benson-Tilsen, Critch, Soares, Taylor, *Logical Induction*, arXiv
1609.03543v5, §3 and §5. "The library" is the pinned checkout under
[ref], paths [ref] relative to it.
[ref] beside this file is "the representation". Steps (i) to (iv) of §3 are proved
here in full; the paper and the library are named beside each as the place where the same
argument stands for a computable process, and no step rests on them. §9 says what was read. All
names are provisional.

Days are indexed from $1$, as in the paper, except in §5. The library indexes from $0$: its day
$n$ is day $n+1$ here, its stage [ref] is $D_{n+1}$, and its error allowance
[ref] $=2^{-(n+1)}$ is $2^{-n}$ of day $n+1$ here.

## 1. Definitions

Sentences are propositional formulas over atoms indexed by the naturals (library [ref]). A
**world** $\mathbb W$ is a truth assignment to the atoms, extended to sentences; for a finite
set $D$ of sentences, $\mathcal{PC}(D)$ is the set of worlds in which every member of $D$ is
true ([ref]). A **belief state** is a function from sentences to
$[0,1]\cap\mathbb Q$ that is $0$ outside a finite set. A **feature** of rank at most $n$ is an
expression built from rational constants and price variables $\phi^{*m}$, $m\le n$, by sum,
product, maximum and the safe reciprocal $x\mapsto\max(1,x)^{-1}$ (library [ref]; the library's
two sharing constructors abbreviate such expressions). An **$n$-strategy** is a finite list of
pairs (feature of rank at most $n$, sentence). Evaluated at belief states $V_1,\dots,V_n$ it is a
finite combination of sentences with real coefficients, and its **value** in a world is
$\mathbb W(S(V))=\sum_i\xi_i(V)\,(\mathbb W(\phi_i)-V_n(\phi_i))$: the shares bought, less their
price. A **trader** is any sequence of $n$-strategies, $n\ge1$; no computability is part of the
word. A trader $T$ **exploits** $P$ relative to a nested sequence $D$ of finite sets of
sentences if the set
$\{\mathbb W(\sum_{i\le n}T_i(P))\mid n\ge1,\ \mathbb W\in\mathcal{PC}(D_n)\}$ is bounded below
and not bounded above (paper, Definition 3.5.1; library [ref]).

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
- *Price search.* For a finite set $R$ of sentences, the rational points of $[0,1]^R$ are
  searched in the order: common denominator $N=1,2,\dots$, and for each $N$ lexicographically.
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
$s_k=1$ and $C_k:=0$ elsewhere. An **environment** is everything here but $\alpha$. It may be
asked:

- (E-a) every $D_n$ is propositionally consistent;
- (E-b) every record atom of episode $k$, the threshold atoms of the losses and of the
  normalised score included, has a literal in $D_{d_{k+\Delta}}$;
- (E-c) the literals of $\mathrm{Prop}$, $\mathrm A$, $\mathrm R$, $\mathrm{In}$, $\mathrm{Run}$,
  $\mathrm{Exec}$ agree with $a_k$, $s_k$, $C_k$, $x_k$ and the schedule;
- (E-d) the selection and the coin are as in [ref] (H1) and (H2).

Under (E-a) and (E-b) each record atom has exactly one literal in $\bigcup_nD_n$: a stage
containing both would be inconsistent.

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
that the market is a logical inductor in the library's sense ([ref] asks
[ref]), says nothing about a trader outside $\mathcal C$, and carries no
probability: measurability is added where [ref] needs it (§4.7).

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
[ref], with the empty infimum as in [ref]). With $C_n$ the least integer above
$\max_{k\le n}\sum_{i\le n}\lVert S^k_i\rVert$,
$$F_n(D_{\le n},Q_{<n}):=\sum_{k\le n}\Bigl(\sum_{b=1}^{C_n}2^{-k-b}\lambda^{b,k}_n+2^{-k-C_n}\Bigr)S^k_n,\tag{F}$$
the paper's trading firm (5.3.2; library [ref], for its own enumeration only). Let
$R_n$ be the finite set of sentences that some $S^k_n$, $k\le n$, trades or whose day-$n$ price
it reads. $\Lambda(D_{\le n})$ is the first point $v$ in the search order of (C) over
$[0,1]^{R_n}$ with
$$\max_{\mathbb W:R_n\to\{0,1\}}\ \mathbb W\bigl(F_n(D_{\le n},Q_{<n})(v)\bigr)\le2^{-n},\qquad Q_m:=\Lambda(D_{\le m}),\tag{S}$$
extended by $0$ outside $R_n$; the recursion is on $n$. This is the paper's 5.1.2 and 5.4.1
(library [ref], [ref]) with the strategies and the stages read from the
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
$\lambda_\tau\in(0,1]$ is defined. Fix $\mathbb W\in\mathcal{PC}(D_\tau)$ and put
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
[ref], [ref], [ref]
in [ref], each for an arbitrary [ref] and [ref].)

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
$i\le n$, which the day's observation contains. (Paper: 5.3.2; library [ref],
[ref], [ref].)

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
[ref], [ref], [ref].)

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
[ref], [ref], [ref].
No the proof assistant declaration covers a sequence of traders that depends on the path.)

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

**Remark (traders that read no record).** For the library's class [ref], whose
traders see only the day, the corresponding statement follows from declarations of the library
and a short argument that is not itself in the proof assistant: [ref] holds for
every [ref], and [ref] depends on [ref] only through the stages up to
day $n$ ([ref], [ref],
[ref] in [ref]). The test traders of §5 are not
in that class.

## 4. The seven checks

The representation's list under E1′, in its numbering.

1. *The enumeration and its syntactic guarantees.* (C) and (D2): each index is total by the
   clock and the fallback, and its output is an $n$-strategy by validation. The class is by
   definition the set of indices. (Paper: Proposition 5.3.1; library [ref],
   [ref].)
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

In this section days are the library's, from $0$: the machine's day-$n$ strategy is the the proof assistant
strategy of day $n$, and the stage it reads is [ref].

The test traders are, for a family [ref] of
[ref], a side [ref], an account
[ref] and a rational [ref], the traders [ref]. Such a trader trades
nothing on a day that is no forecast day [ref], and nothing when [ref]. On day
[ref] with [ref] its trades are, for each entry [ref] of
[ref], the pair [ref] with [ref]
([ref], [ref]). [ref] has [ref] entries; a coefficient [ref] is built from
[ref] and [ref] of [ref], has at most $38$ nodes, and its leaves are the constants
[ref], [ref], [ref], $0$, $\pm1$ and the day-[ref] prices of [ref] and
[ref]. [ref] is [ref] multiplied, for each $k'<k$ in turn, by
[ref], where [ref] is the account's unit list of
episode $k'$: [ref] when $k'\equiv j$, empty otherwise. [ref] adds, per
entry [ref], the term [ref]: the realised truth value
[ref] enters as the constant $0$ or $1$. The truth values are [ref] for [ref] and
[ref] for [ref]. The truth values of episode $k$ itself do not
occur in the trades of day [ref].

**The data and the hypotheses.** A family's **fixed data** are [ref], [ref], [ref], [ref], [ref],
[ref]: everything of a [ref] but [ref] and [ref]. The **designated atoms** of episode $k$ are the
atoms occurring in [ref] or in [ref], [ref].

- (R1) *Forecast-day decoding.* From $n$ in unary, whether $n=$ [ref] for some $k$, and that
  $k$, are computable in time polynomial in $n$.
- (R2) *Meshes and parameters.* [ref] and [ref] are computable from $k$ in time polynomial
  in [ref], and [ref] $\le q($[ref]$)$ for a polynomial $q$. The bound is in the day on which
  the mesh is used: for a family whose mesh at $k$ is the loss mesh $M_{k+s}$ of a later
  episode, it asks $M_{k+s}\le q(d_k)$, which $M_{k+s}\le q(d_{k+s})$ does not give.
- (R3) *Sentences.* [ref] and [ref], [ref], are computable from $(k,t)$ in time
  polynomial in [ref]. A sentence is a propositional formula, so its truth value under an
  assignment to its atoms is computed in time linear in its length.
- (R4) *Stable and timely literals.* A stage sequence $D$ is **admissible** for the family if
  there is a truth assignment $\nu$ to the designated atoms such that, for every $k$ and every
  designated atom $\alpha$ of episode $k$, the literal of $\alpha$ that is true under $\nu$ is
  in [ref] and the opposite literal is in no stage.

For an admissible $D$, $\nu$ is unique; [ref] is the [ref] with the fixed data and
[ref] $:=\nu($[ref]$)$, [ref] $:=\nu($[ref]$)$, and $\tau_D:=$ [ref].
Under (E-a) and (E-b) with the lags of the table below, the run's stage sequence is admissible.

**Proposition 4.** Let the fixed data of a family satisfy (R1) to (R3), and fix [ref],
[ref] and a rational [ref]. There is an index $\kappa$, that is, one clocked record-query
machine, depending on neither the stages nor the prices, such that for every stage sequence $D$
admissible for the family and every sequence $P$ of belief states,
$$T^\kappa[D,P]=\tau_D .$$

*Proof.* **The emitter.** On day $n$:

1. Decode by (R1). If $n$ is no forecast day, or $n=$ [ref] with [ref], write the
   empty list and halt.
2. For $k'=0,\dots,k-1$ with $k'\equiv j$: compute [ref] and [ref] (R2); for
   $t<$ [ref] compute [ref] and [ref] (R3); for each atom $\alpha$ occurring in them ask
   "is $\alpha\in$ [ref]?" and "is $\neg\alpha\in$ [ref]?"; if the answers are not exactly
   one yes, write the empty list and halt; otherwise evaluate [ref] and [ref]. Write the
   list [ref], pair by pair, and from it the feature [ref]. For
   $k'\not\equiv j$ the feature is [ref].
3. Write [ref], starting from [ref] and wrapping once per $k'<k$.
4. Compute [ref], [ref], [ref], [ref]; for each entry of [ref] write the
   pair [ref].

**It emits $\tau_D$.** For $k'\equiv j$, $k'<k$: $k'\le k-$ [ref] $-1$, so
[ref] $\subseteq$ [ref], the stage read. By (R4) the true literal of
each designated atom of episode $k'$ is in it and the opposite literal is not, so step 2 reads
$\nu$, does not halt early, and computes [ref] and [ref]. Steps 2 to 4 are the
recursions [ref], [ref], [ref] and [ref] in the same data, so the list written is
[ref], and on the other days the empty list, as [ref] gives
([ref], [ref]). The machine asks no price, so the output is the same for every $P$.

**Rank.** Every price leaf written on day [ref] is [ref] with $k''\le k$, a day at
most [ref] since [ref] is increasing ([ref]): the output passes validation. The
price leaves of [ref] are of the days [ref], $k'<k$, strictly earlier than the trading day, and
its truth-value constants are of episodes $k'\le k-$ [ref] $-1$, read from the stage of the
trading day.

**Bounds.** Put $n=$ [ref]; $k\le n$ ([ref]). Take $q$ nondecreasing and let $p$ be a
nondecreasing polynomial bounding the times in (R2) and (R3), so that for every $k'\le k$:
[ref] $\le q(n)$, and the sentences of episode $k'$ and the numerators and denominators of
[ref] and its inverse have encoded length at most $p(n)$.

- *Leaves.* A constant is [ref], $0$, $\pm1$, [ref], [ref] or its inverse; a price leaf
  is a sentence of some episode $k'\le k$ and a day index at most $n$. Every leaf has encoded
  length at most $\ell(n):=p(n)+2\log_2(q(n)+1)+\log_2(n+1)+|\varepsilon|+c$, $c$ an absolute
  constant.
- *Nodes.* A unit coefficient has at most $38$. [ref] of a list of $2m$ entries has at most
  $90m+1$: per entry the coefficient and $7$ more. [ref] has at most
  $w(n):=1+n\,(90\,q(n)+6)$: per $k'$ the [ref] and $5$ more. A trade's coefficient has at most
  $w(n)+41$. The strategy has at most $2q(n)$ entries.
- *Encoded output.* At most $2q(n)\bigl((w(n)+41)(\ell(n)+c)+p(n)\bigr)$, a polynomial in $n$ of
  the order $n\,q(n)^2\,p(n)$; the repeated copy of [ref] in every entry is counted.
- *Query cost.* At most $n\,(q(n)+1)$ sentences are evaluated, each with at most $p(n)$ atom
  occurrences, two queries per occurrence, each of cost at most $p(n)+\log_2(n+1)+c$: a
  polynomial.
- *Work.* The decoding (R1); at most $n\,(q(n)+1)+q(n)+1$ computations of (R2) and (R3), each
  within $p(n)$; formula evaluation, linear; writing the output, linear in its length up to the
  polynomial overhead of the machine model. A polynomial.

A clock of (C) lies above the sum, and the machine with that clock is the index $\kappa$.
$\square$

Every bound closes. The proposition is membership in the class $\mathcal C$ of (D2) under the
encoding conventions of (C); the node counts are recomputed by [ref] ([ref]). Not
checked: that the same emitter meets a polynomial bound in the library's own strategy encoding
([ref], through [ref] and [ref]), which the theorem here does not use; a
polynomial-time translation from the tree encoding would give it. Each family has its own
schedule [ref] in the proposition, so families with separate forecast days are covered family by
family.

**The families of the representation**, with forecast days $d_k$ and loss mesh $M_k$:

| family | condition [ref] | thresholds [ref], [ref] mesh | mesh at $k$ | literals needed by day | lag |
|---|---|---|---|---|---|
| [ref] | $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$ | the atom "$\tilde S_k>t/M_k$" | $M_k$ | $d_{k+\Delta}$ | $\Delta-1$ |
| [ref] | $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |
| [ref] | $\mathrm R_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |

(R1) to (R3) hold for them when $n\mapsto$ "is $n$ some $d_k$, and which" and $k\mapsto M_k$ are
computable in time polynomial in $n$ and in $d_k$, $M_{k+H}\le q(d_k)$, and the atom indices are
computable in polynomial time; for instance $d_k=3k$ and $M_k=k+1$, with $\eta_k=2^{-k}$. A mesh
that no program computes, or one above every polynomial in the trading day, takes the trader
out of the proposition. The first row needs threshold atoms of the normalised score
$\tilde S_k$ itself in the record: thresholds of $V_k$ on the grid $t/M_k$ together with $N_k$
do not determine them. The representation's §1 names them.

## 6. Corollary

**Corollary 5.** Let the coupled run use $\Lambda$ of Theorem E1′, the adviser's rule of the
representation's §1, floors $\eta_k=2^{-k}$, the three families of the table of §5 on the one
forecast schedule $(d_k)$, with $M_k\to\infty$ and (R1) to (R3), and an environment satisfying
(E-a), (E-b) and (E-c). Read [ref] as the run's prices, [ref] as the run's stages, and the
record sequences [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref] off the record.

*Sure part.* Along every such run, the following fields and hypotheses of [ref] and
[ref] hold:

| field or hypothesis | why |
|---|---|
| [ref], [ref] of [ref], [ref], [ref] | belief states take values in $[0,1]$; $\sum_k2^{-k}\le2$ |
| [ref], [ref] of [ref], [ref], [ref] | (E-b) with the lags of §5, and (E-a) |
| [ref], [ref], [ref] | $M_k\to\infty$, the same mesh for every slot |
| [ref], [ref], [ref] | Theorem E1′ (a) and Proposition 4: by (E-a), (E-b) the stages are admissible, and each test trader is a realised trader of $\mathcal C$ |
| [ref], [ref], [ref], [ref], [ref], [ref] | (E-c) and the schedule |
| [ref], [ref], [ref] | the threshold atoms of the loss and of the normalised score mean what they say: a condition on the record |
| [ref], [ref] of [ref] | his rule proposes only admissible slots and one within $\varepsilon_k$ of the best admissible by $g_k$ |
| [ref] of [ref]; [ref] when the $\varepsilon_k$ are bounded | $\min(W,\alpha_k)\le W$; a bounded sequence has a finite $\bar\varepsilon$ |

The ranges of [ref], [ref], [ref] are further conditions on the record.

*Almost-sure part.* For each environment that is measurable in the sense of [ref] (H0)
and satisfies (H2), outside a null set that depends on the environment, on the event that
infinitely many episodes are selected: [ref] for every coordinate, and [ref], [ref], [ref]
([ref], Theorem B and its corollary).

*Together.* The three inequalities of [ref] hold for the coupled run outside that null
set, on the intersection of that event with the event that the record conditions above hold.
The non-exploitation fields hold surely; the conclusion is almost sure on an event.

The correspondence of each field with an object of the run is a reading of the the proof assistant
definitions; no machine checks it, and review 62 could not, the identifiers being hidden from
it. With separate forecast schedules for the families the sure part's [ref], [ref], [ref] stand
by Proposition 4; the rest of the corollary is stated for one schedule.

## 7. Confidence

Classes: *proved here*; *routine by the paper*; *argued, with the gap named*.

| step | class | what it rests on, or the gap |
|---|---|---|
| (i) price selection | proved here | Lemma P: the clipped fixed point, the bound over every Boolean world, a rational point near it. Brouwer's theorem is cited. Needs the firm's coefficients continuous and exactly computable at rational prices (§3.2) |
| (ii) budgeting | proved here | Lemma B by the first violation, for any nested finite stages, consistent or not; Lemma 2; the finite scan over the atoms of the stage, the trade and the earlier holdings |
| (iii) the firm | proved here | the bound $C_n$ computed from syntax by $\beta$ and (N); the tail of the budget sum collapses to one term |
| (iv) no exploitation | proved here | Lemma 1 (agreement of values along the one run), the rearrangement by absolute convergence, $\sum2^{-k-b}b=2$ ([ref]), and (1). No the proof assistant declaration covers a path-dependent sequence of traders |
| check 1, enumeration | proved here | by definition of the class, total by the clock and the fallback, under the conventions (C) |
| check 2, continuity | proved here | features are continuous; the multipliers are minima of finitely many continuous functions; the observation is fixed during the day |
| check 3, budgeting on the revealed process | proved here | the scan reads no stage after $D_n$; Lemma 2 |
| check 4, no future entry in price selection | proved here | $\Lambda$ is defined by recursion on the length of $D_{\le n}$ |
| check 5, resource convention and computability of $\Lambda$ | proved here, as an explicit terminating procedure | (C) and §3.5. Formalised against no machine model; no time bound for the market |
| check 6, order within a day | proved here | total rules for proposal, selection, execution, history extraction and record; induction on (day, step) |
| check 7, measurability | proved here | Lemma 3; countability of $\mathcal O$ |
| test traders in the class | proved here, under (R1) to (R4) | Proposition 4: the emitter's loops, with polynomial bounds on output, queries and work, and the rank check. In the encoding of (C); the library's own strategy encoding is not checked. A mesh not computable in polynomial time, or not polynomially bounded in the trading day, fails (R2) |
| corollary | argued, with the gap named | the sure part is E1′ (a) with Proposition 4 and conditions on the record; the almost-sure part is [ref]. The gap: the field-by-field correspondence with [ref] is a reading of the the proof assistant definitions that nothing checks |

## 8. What this does not establish

- That the market is a logical inductor in the library's sense, or satisfies any property of the
  paper's §4 that is proved from traders outside $\mathcal C$ or from a computable process.
- Anything in the proof assistant. The only kernel-checked existence statement near this one is the Remark of
  §3.5, for traders that read no record, and its gluing step is on paper.
- A time bound for $\Lambda$, or a rate.
- That an environment meeting (E-a) to (E-c) and T1's conditions on the record exists; those are
  hypotheses on the world.
- Non-exploitation by traders with more than polynomial time, or with access to anything not
  yet revealed.
- That the paper's lemmas, as worded, cover a process that is not computable. The proofs of §3
  do not use them.

## 9. Sources

The paper, arXiv 1609.03543v5, printed pages 14 to 20 (Definitions 3.0.1 to 3.5.1) and 50 to 57
(§5.1 to §5.4 with their proofs), and the library files [ref],
[ref], [ref], [ref], [ref],
[ref], [ref], [ref] were read first-hand
by the writer of this document's first text (the round's third follow-up); the paper labels and
library names above are from that reading. For the present text the the proof assistant definitions [ref],
[ref], [ref], and in [ref] and [ref] [ref],
[ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref]
and [ref] were read again, and the paper was not. Not read: the paper's Appendix A.2
(the grammar of expressible features), its Theorem 3.6.1, §4 and §7.3;
[ref] and [ref]; the library's proofs beyond the
declarations named.


---

# Document 2

# (B4) from the coin: the schedule is balanced with probability one

**Standing.** Proofs on paper. No machine has checked them. One outside mathematical review
(review 62, [ref]) read an earlier text with identifiers replaced by [ref] and found
the argument sound with the qualifications now made in §1, §2, §5 and §6; it did not check the
library's declarations, and nobody outside has read the present text. Provenance [ref].
Nothing here is a registered claim. The setting is the coupled run of [ref] (D1) to
(D4), and the one fact taken from that file is its Lemma 3 (measurability, §4, check 7). The
probability used is elementary and proved here in full: no theorem is cited by a label. All
names are provisional.

**Almost surely on an event.** "With probability one, on the event $G$, $Q$" means
$\Pr(G\cap\{Q\text{ fails}\})=0$. Nothing is conditioned on $G$; when $\Pr(G)=0$ the statement
holds and says nothing. The null set depends on the environment and on the sequence
weighted; countably many such statements hold together outside one null set, and no single null
set is claimed for all environments or all adapted sequences.

## 1. The probability space

$(\Omega,\mathcal A,\Pr)$ carries the coupled run.

**(H0)** Every object the run generates is a random element: the stages $D_{\le n}$ take values
in the countable set $\mathcal O$, and the environment's rule is a measurable function of what
precedes it and of its own randomness.

The within-day order of [ref] (D1) on a forecast day $d_k$ is: prices, proposal $a_k$,
selection indicator $s_k\in\{0,1\}$, coin $C_k\in\{0,1\}$, execution, record. Two
$\sigma$-algebras per episode:

- $\mathcal H_k$: everything generated before $s_k$. It contains the stages $D_{\le d_k}$, the
  prices through day $d_k$, the proposal $a_k$, the indicators and coins $s_j,C_j$ of all
  earlier episodes $j<k$ **whether or not the record has revealed them yet**, and whatever
  randomness the environment has used.
- $\mathcal F_k:=\sigma(\mathcal H_k,s_k)$: everything generated before the coin of episode $k$.

So $\mathcal H_k\subseteq\mathcal F_k\subseteq\mathcal H_{k+1}$, and $C_k$ is
$\mathcal H_{k+1}$-measurable; put $C_k:=0$ where $s_k=0$ (no coin is tossed). $\mathcal F_k$ is
the representation's "everything available immediately before the coin of episode $k$", with
"available" read as *generated*: the revealed prefix alone need not contain the coins of the
last $\Delta-1$ episodes, and the sums below are then not adapted to it.

**(H1) Selection.** Episode $k$ is **eligible**, $e_k=1$, if it lies outside every stretch and
$a_k\ne0$; $e_k$ is a function of $a_k$ and of the earlier starts, so it is
$\mathcal H_k$-measurable. The selection probability $p_k\in[0,1]$ is $\mathcal H_k$-measurable;
it may depend on the whole past. $s_k\le e_k$ and $\Pr(s_k=1\mid\mathcal H_k)=e_kp_k$. The
representation asks more, that $p_k$ be fixed before the proposal; $\mathcal H_k$ contains the
proposal, so measurability does not say that, and no proof below uses it.

**(H2) The coin.** $\Pr(C_k=1\mid\mathcal F_k)=\tfrac12$ on $\{s_k=1\}$.

(H2) is a hypothesis of its own. The order within the day makes $s_k$ and the forecasts
$\mathcal F_k$-measurable; it does not make the coin fair. A coin tossed after them can still be
biased or correlated with what came before.

Episode $k$ is a sampled A-start if $s_kC_k=1$ and a sampled R-start if $s_k(1-C_k)=1$. Counts
before $n$: $N_n:=\sum_{k<n}s_k$, $N^{\mathrm A}_n:=\sum_{k<n}s_kC_k$,
$N^{\mathrm R}_n:=N_n-N^{\mathrm A}_n$.

## 2. The statement

For a Boolean sequence $\mathsf s$ and reals $x_k$, $\mathrm{savg}\,\mathsf s\,x\,n$ is the sum
of $x_k$ over the $k<n$ with $\mathsf s_k$ true, divided by their number, and $0$ when there is
none ([ref] of [ref]).

**Theorem B.** Assume (H0) and (H2). Let $x_k\in[0,1]$ be $\mathcal F_k$-measurable for every $k$. Then with probability one, on the
event $\{N_n\to\infty\}$:

1. $N^{\mathrm A}_n/N_n\to\tfrac12$ and $N^{\mathrm R}_n/N_n\to\tfrac12$; so
   $N^{\mathrm A}_n\to\infty$, $N^{\mathrm R}_n\to\infty$ and
   $N^{\mathrm A}_n/N^{\mathrm R}_n\to1$;
2. for every $\gamma>0$ there is $N_0$ such that for all $n\ge N_0$,
   $\bigl|\mathrm{savg}\,\mathsf s^{\mathrm A}\,x\,n-\mathrm{savg}\,\mathsf s^{\mathrm R}\,x\,n\bigr|\le\gamma$,
   where $\mathsf s^{\mathrm A}_k$ is "$k$ is a sampled A-start" and $\mathsf s^{\mathrm R}_k$
   "$k$ is a sampled R-start".

**Corollary (the the proof assistant hypotheses).** Fix a coordinate $i$ and take $x_k:=\hat\ell_{k,i}(0)$, his
reference forecast, which in [ref] is [ref] $=$ [ref]. Statement 2
is then, word for word, [ref] for [ref], the
hypothesis [ref] of [ref] at $i$. Statement 1 gives the hypotheses [ref] and [ref] of
[ref] (for every $C$ the counts [ref], [ref] are eventually at least $C$).

[ref]'s third count is [ref], where [ref] is
"his proposal is executed in episode [ref]" and [ref] is the number of such [ref]
([ref]). [ref] has the field [ref]:
a sampled A-start executes the proposal. So [ref] for every [ref], and [ref]
gives [ref]. That one-line step is on paper; no the proof assistant declaration states it.

The coordinates are finitely many, so with probability one, on $\{N_n\to\infty\}$, [ref] holds
for every $i$ together with [ref], [ref] and [ref]. This is the representation's "balanced" over
the weightings "selected" and "selected, times his reference forecast at coordinate $i$". The
identification of [ref], [ref] and [ref] with the run's indicators and forecasts is a
reading of the the proof assistant definitions; the remaining hypotheses of [ref] are conditions on the
record and the market ([ref], Corollary 5).

*The measurability the forecast needs.* $x_k$ must be $\mathcal F_k$-measurable and in $[0,1]$.
It is in $[0,1]$ as an average of capped ratios of nonnegative prices. By [ref]
Lemma 3 it is a function of $D_{\le d_k}$, hence $\sigma(D_{\le d_k})$-measurable, and
$\sigma(D_{\le d_k})\subseteq\mathcal H_k\subseteq\mathcal F_k$. The reason is the within-day
order: the forecast of episode $k$ is computed from the prices of day $d_k$, which are fixed
before the coin of episode $k$ is tossed and are a function of what was revealed before them.
Nothing is assumed about how he computes. Lemma 3 gives measurability of a function of the
prefix; that this function is the library's forecast is the reading above.

## 3. Two lemmas

**Lemma 1 (a martingale with summable variances converges).** Let $(\mathcal E_k)_{k\ge0}$ be an
increasing sequence of $\sigma$-algebras and $Z_k$ random variables with $|Z_k|\le1$, $Z_k$
$\mathcal E_{k+1}$-measurable, $\mathbb E[Z_k\mid\mathcal E_k]=0$ and
$\sum_k\mathbb E[Z_k^2]<\infty$. Then $M_n:=\sum_{k<n}Z_k$ converges to a finite limit with
probability one.

*Proof.* $M_m$ is $\mathcal E_m$-measurable and bounded by $m$. For $m\le N$,
$$\mathbb E[M_N-M_m\mid\mathcal E_m]=\sum_{m\le k<N}\mathbb E\bigl[\mathbb E[Z_k\mid\mathcal E_k]\bigm|\mathcal E_m\bigr]=0.\tag{1}$$
*Orthogonality.* For $j<k$, $Z_j$ is bounded and $\mathcal E_k$-measurable, so
$\mathbb E[Z_jZ_k]=\mathbb E[Z_j\,\mathbb E[Z_k\mid\mathcal E_k]]=0$. Hence for $n<N$,
$\mathbb E[(M_N-M_n)^2]=\sum_{n\le k<N}\mathbb E[Z_k^2]\le r_n:=\sum_{k\ge n}\mathbb E[Z_k^2]$,
and $r_n\to0$.

*A maximal inequality.* Fix $n<N$ and $\varepsilon>0$. For $n<m\le N$ let $G_m$ be the event
that $|M_m-M_n|\ge\varepsilon$ and $|M_l-M_n|<\varepsilon$ for $n<l<m$. The $G_m$ are disjoint,
$G_m\in\mathcal E_m$, and their union is $\{\max_{n<m\le N}|M_m-M_n|\ge\varepsilon\}$. On each,
$$(M_N-M_n)^2\ \ge\ (M_m-M_n)^2+2(M_m-M_n)(M_N-M_m).$$
$\mathbf 1_{G_m}(M_m-M_n)$ is bounded and $\mathcal E_m$-measurable, so by (1) the expectation
of $\mathbf 1_{G_m}(M_m-M_n)(M_N-M_m)$ is $0$. Therefore
$\mathbb E[(M_N-M_n)^2\mathbf 1_{G_m}]\ge\varepsilon^2\Pr(G_m)$, and summing over $m$,
$$\Pr\Bigl(\max_{n<m\le N}|M_m-M_n|\ge\varepsilon\Bigr)\le\frac{r_n}{\varepsilon^2}.$$
*Convergence.* Letting $N\to\infty$, the events increase, so
$\Pr(\sup_{m>n}|M_m-M_n|>\varepsilon)\le r_n/\varepsilon^2$. The event "for every $n$,
$\sup_{m>n}|M_m-M_n|>\varepsilon$" is contained in each of these, so its probability is at most
$\inf_nr_n/\varepsilon^2=0$. Applying this to $\varepsilon=1/j$, $j=1,2,\dots$: with probability
one, for every $j$ there is $n$ with $|M_m-M_n|\le1/j$ for all $m>n$. So $(M_n)$ is a Cauchy
sequence. $\square$

**Lemma 2 (Kronecker).** Let $0<b_0\le b_1\le\cdots$ with $b_n\to\infty$ and let $a_k$ be reals
such that $\sum_ka_k/b_k$ converges. Then $b_n^{-1}\sum_{k\le n}a_k\to0$.

*Proof.* Put $S_n:=\sum_{k\le n}a_k/b_k$, $S_{-1}:=0$, $S:=\lim S_n$. Summing by parts,
$$\sum_{k\le n}a_k=\sum_{k\le n}b_k(S_k-S_{k-1})=b_nS_n-\sum_{k<n}(b_{k+1}-b_k)S_k.$$
Divide by $b_n$. The weights $w_{n,k}:=(b_{k+1}-b_k)/b_n$, $k<n$, are nonnegative, sum to
$1-b_0/b_n\to1$, and each tends to $0$ as $n\to\infty$. For any $K$,
$\bigl|\sum_{k<n}w_{n,k}(S_k-S)\bigr|\le\sum_{k<K}w_{n,k}|S_k-S|+\sup_{k\ge K}|S_k-S|$; the
first term tends to $0$ with $n$ and the second is small for $K$ large. So
$\sum_{k<n}w_{n,k}S_k\to S$ and $b_n^{-1}\sum_{k\le n}a_k\to S-S=0$. $\square$

## 4. The strong law over selected episodes

**Lemma 3.** Assume (H0) and (H2). Let $y_k$ be
$\mathcal F_k$-measurable with $|y_k|\le1$, and $\zeta_k:=s_k(2C_k-1)$. Then with probability
one, on $\{N_n\to\infty\}$,
$$\frac1{N_n}\sum_{k<n}\zeta_ky_k\ \longrightarrow\ 0 .$$

*Proof.* Put $b_k:=\max(1,N_{k+1})$, where $N_{k+1}=N_k+s_k$ is the number of selected episodes
up to and including $k$. It is $\mathcal F_k$-measurable, because the selection of episode $k$
is known before its coin. Put $Z_k:=\zeta_ky_k/b_k$ and $\mathcal E_k:=\mathcal F_k$.

- $|Z_k|\le1$, and $Z_k$ is $\mathcal F_{k+1}$-measurable, since $C_k$ is
  $\mathcal H_{k+1}$-measurable.
- $\mathbb E[Z_k\mid\mathcal F_k]=(s_ky_k/b_k)\,\mathbb E[2C_k-1\mid\mathcal F_k]=0$: on
  $\{s_k=1\}$ by (H2), and on $\{s_k=0\}$ because of the factor $s_k$.
- $Z_k^2\le s_k/b_k^2$, and $\sum_ks_k/b_k^2\le\sum_{m\ge1}1/m^2\le2$ along every path: at the
  $m$-th selected episode $k$, $b_k=N_{k+1}=m$. So $\sum_k\mathbb E[Z_k^2]\le2$.

By Lemma 1, $\sum_kZ_k$ converges with probability one. On the intersection of that event with
$\{N_n\to\infty\}$, $b_k$ is nondecreasing and tends to infinity, and Lemma 2 with
$a_k:=\zeta_ky_k$ gives $b_n^{-1}\sum_{k\le n}\zeta_ky_k\to0$; for $n$ large $b_n=N_{n+1}$.
$\square$

**Proof of Theorem B.** Let $U_n:=\sum_{k<n}\zeta_k=N^{\mathrm A}_n-N^{\mathrm R}_n$,
$X_n:=\sum_{k<n}\zeta_kx_k$ and $T_n:=\sum_{k<n}s_kx_k\in[0,N_n]$. By Lemma 3 with $y_k=1$ and
with $y_k=x_k$, outside a null set, on $\{N_n\to\infty\}$: $U_n/N_n\to0$ and $X_n/N_n\to0$.

1. $N^{\mathrm A}_n=(N_n+U_n)/2$ and $N^{\mathrm R}_n=(N_n-U_n)/2$, so both ratios tend to
   $\tfrac12$.
2. The sum of $x_k$ over sampled A-starts before $n$ is $(T_n+X_n)/2$, over sampled R-starts
   $(T_n-X_n)/2$. For $n$ large both counts are positive, and
   $$\mathrm{savg}\,\mathsf s^{\mathrm A}\,x\,n-\mathrm{savg}\,\mathsf s^{\mathrm R}\,x\,n=\frac{T_n+X_n}{N_n+U_n}-\frac{T_n-X_n}{N_n-U_n}=\frac{2\bigl(X_n/N_n-(T_n/N_n)(U_n/N_n)\bigr)}{1-(U_n/N_n)^2}\ \longrightarrow\ 0,$$
   since $T_n/N_n\in[0,1]$. $\square$

## 5. The adversary, and the selection probability

The environment may be adversarial and may use everything generated so far, the coins of
earlier episodes included, in choosing its record entries, in what it lets him observe, and so
in his later proposals and forecasts. All of that is inside $\mathcal F_k$ at episode $k$, and
(H2) is fairness *given* $\mathcal F_k$: what the environment cannot do is see the coin of
episode $k$ before it is tossed. After the toss it may react to it freely; the later terms
$\zeta_{k'}y_{k'}$ remain martingale differences because $y_{k'}$ and $s_{k'}$ need only be
$\mathcal F_{k'}$-measurable. Three things would break the proof. The within-day order excludes
two: a selection indicator fixed after the coin (then $b_k$ and $s_k$ are not
$\mathcal F_k$-measurable, and selecting only where the coin shows A makes every count
one-sided), and a forecast computed after the coin. The third, a coin whose bias depends on the
past, is excluded by (H2) and by nothing else.

What Theorem B uses is that $s_k$ and $x_k$ are $\mathcal F_k$-measurable, that $C_k$ is
$\mathcal F_{k+1}$-measurable, and (H2). The selection probability plays no part in it: $p_k$
may depend on the past in any measurable way, may vanish, and need not be known to him or
hidden from him. Proposition C uses that $e_k$ and $p_k$ are $\mathcal H_k$-measurable and
$\Pr(s_k=1\mid\mathcal H_k)=e_kp_k$.

**Another filtration.** The proof of Theorem B stands with any increasing $(\mathcal G_k)$ in
the place of $(\mathcal F_k)$ for which $s_k$, $N_{k+1}$ and $x_k$ are $\mathcal G_k$-measurable,
$C_k$ is $\mathcal G_{k+1}$-measurable and (H2) holds given $\mathcal G_k$. The revealed prefix
alone does not meet the measurability conditions when a coin is revealed later than the next
episode; and fairness given the revealed prefix does not give fairness given a $\sigma$-algebra
that also contains the selection or other unrevealed information.

**Proposition C.** Assume (H0) and (H1). With probability one, on the event
$\{\sum_ke_kp_k=\infty\}$, $N_n\to\infty$.

*Proof.* Put $q_k:=e_kp_k$, $b_k:=1+\sum_{j\le k}q_j$, $b_{-1}:=1$, both
$\mathcal H_k$-measurable, and $Z_k:=(s_k-q_k)/b_k$, $\mathcal E_k:=\mathcal H_k$. Then
$|Z_k|\le1$, $Z_k$ is $\mathcal H_{k+1}$-measurable, $\mathbb E[Z_k\mid\mathcal H_k]=0$ by (H1),
and $\mathbb E[Z_k^2\mid\mathcal H_k]=q_k(1-q_k)/b_k^2\le q_k/b_k^2$. Along every path
$$\sum_k\frac{q_k}{b_k^2}\le\sum_k\frac{b_k-b_{k-1}}{b_kb_{k-1}}=\sum_k\Bigl(\frac1{b_{k-1}}-\frac1{b_k}\Bigr)\le1,$$
so $\sum_k\mathbb E[Z_k^2]\le1$. By Lemma 1, $\sum_kZ_k$ converges with probability one. Where
moreover $\sum_kq_k=\infty$, $b_k\to\infty$ and Lemma 2 gives
$b_n^{-1}\sum_{k\le n}(s_k-q_k)=(N_{n+1}-b_n+1)/b_n\to0$, so $N_{n+1}/b_n\to1$ and
$N_n\to\infty$. $\square$

## 6. What is not shown

- **That infinitely many episodes are selected.** Proposition C reduces it to
  $\sum_ke_kp_k=\infty$, which depends on him: on his proposal differing from slot $0$ at
  infinitely many episodes outside every stretch, with selection probabilities there that are
  not summable. An adviser who from some episode on proposes only the reference plan has
  $N_n$ bounded, and Theorem B then says nothing; nor do (L2), (L3).
- **A statement along every realisation.** The conclusion holds outside a null set, which
  depends on the environment and on the weight sequence, in contrast with [ref]
  Theorem E1′, which holds along every realisation.
- **Weights not measurable before the coin, and all weights at once.** The theorem is for each
  $\mathcal F$-adapted sequence $x$ separately, hence for countably many together; it fails for
  $x_k:=C_k$.
- **A rate**, and anything about the density of the selected episodes.
- **That a physical coin satisfies (H2).** (H0) to (H2) are the model of the coin.
- **The identification with [ref].** That the selected A- and R-indicators and the forecast
  sequences of the run are the fields [ref], [ref] and [ref] is read off the the proof assistant definitions
  and checked by no machine.


---

# Document 3

# T3′ for an unending horizon, and the computability of the gate

**Standing.** Proofs on paper. No machine has checked them. One outside mathematical review
(review 62, [ref]) read an earlier text with identifiers replaced by [ref]; it found
the passage to the unending horizon sound and its computability section wrong in the places
§2 now replaces. It did not check the library's declarations, and nobody outside has read the
present text. Provenance [ref]. Nothing here is a registered claim. The finite statements
used are declarations of [ref]
([ref] has their register); "the file" below. T3′ is an additional probabilistic
model and no consequence of logical induction. All names are provisional.

## 1. From "for every $n$" to "ever"

**Setting.** That of the file: finite sets $O$ of observations, $A$ of acts, $M$ of models and
$B$ of bookkeeping states; a [ref] $W$ with kernels $\kappa_\nu(p,a,\cdot)$ and a listed event
$E$ on executed records that is closed under extension; **one** [ref] $P$, candidate-set
map $C$, [ref] $U$, [ref] $c$ for $(U,C)$ and budget $\Lambda\ge0$ with
[ref], the same at every number of decisions; a model $\mu$ and a bookkeeping state
$b$. Certificates or protocols that vary with the horizon do not define one unending statement.

**(O1) The measure.** $\Omega:=(A\times B\times O)^{\mathbb N}$ with the product
$\sigma$-algebra. For each $n$ the protocol and the kernel of $\mu$ define a probability $\Pr_n$
on $(A\times B\times O)^n$: the weight of a sequence is the product over its steps of
$P.\mathrm{step}(p,b)(a,b')\cdot\kappa_\mu(p,a,o)$, $p$ the executed record and $b$ the
bookkeeping state before the step. Summed over the step's outcomes,
$\sum_{a,b',o}P.\mathrm{step}(p,b)(a,b')\,\kappa_\mu(p,a,o)=\sum_{a,b'}P.\mathrm{step}(p,b)(a,b')=1$
([ref], [ref]), so $\Pr_{n+1}$ has marginal $\Pr_n$ on the first $n$ steps.
The spaces are finite, so by Kolmogorov's extension theorem there is a unique probability
$\Pr_\mu$ on $\Omega$ whose marginal on the first $n$ steps is $\Pr_n$ for every $n$.
Kolmogorov's theorem is cited and not proved here.

**(O2) The finite quantities are probabilities of cylinder events.** Let $p_n(\omega)$ be the
executed record after $n$ steps, $E_n:=\{\omega:E(p_n(\omega))\}$ and
$X_n:=\{\omega:\mu\notin C(p_m(\omega))\text{ for some }m\le n\}$; $m=0$ is the initial record.
Then, for the process started at a record $p$ and state $b$,
$$\Pr(E_n)=\texttt{prob}\ P\ \mu\ n\ p\ b,\qquad \Pr(X_n)=\texttt{pexcl}\ W\ P\ C\ \mu\ n\ p\ b ,$$
by induction on $n$. *Base.* [ref] is the indicator of $E(p)$ ([ref] at $0$ is
[ref]), and [ref] is $1$ if $\mu\notin C(p)$ and $0$ otherwise: exclusion at
the initial record counts. *Step.* [ref] at $n+1$ is the average of [ref] at $n$ over the next
step, which is the probability of $E_{n+1}$ decomposed by the first step. [ref] at $n+1$ is
$1$ where $\mu\notin C(p)$ and otherwise the same average, which is the probability of the union
over $m\le n+1$ decomposed by the first step. Take $p=[\,]$. This identification is argued here
and is in no the proof assistant declaration.

**(O3) Monotone limits.** $E$ is closed under extension ([ref]), so $E_n\subseteq E_{n+1}$;
$X_n\subseteq X_{n+1}$ by definition, whether or not the model later re-enters the candidate
set. Put $E_\infty:=\bigcup_nE_n$ ("$\mathcal E$ ever") and $X_\infty:=\bigcup_nX_n$ ("$\mu$ is
ever excluded"). By continuity of a probability along an increasing union,
$$\Pr_\mu(E_\infty)=\sup_n\Pr_\mu(E_n),\qquad \Pr_\mu(X_\infty)=\sup_n\Pr_\mu(X_n).$$

**Theorem O.** In the setting above,
$$\Pr_\mu(\mathcal E\text{ ever})\ \le\ \min\bigl\{1,\ U_\mu([\,])+\Lambda+\Pr_\mu(\mu\text{ is ever excluded})\bigr\}.$$
If $C$ is the relative-threshold set [ref] with $\delta\ge0$, then
$\Pr_\mu(\mu\text{ is ever excluded})\le\delta$ and
$\Pr_\mu(\mathcal E\text{ ever})\le\min\{1,\ U_\mu([\,])+\Lambda+\delta\}$.

*Proof.* [ref] of the file with (O2): for every $n$,
$\Pr_\mu(E_n)\le U_\mu([\,])+\Lambda+\Pr_\mu(X_n)\le U_\mu([\,])+\Lambda+\Pr_\mu(X_\infty)$. The
right-hand side does not depend on $n$; take the supremum over $n$ on the left and use (O3).
For the threshold set, [ref] with (O2) gives $\Pr_\mu(X_n)\le\delta$ for every $n$, and
(O3) gives $\Pr_\mu(X_\infty)\le\delta$. $\square$

No union bound over horizons, independence or Fatou's lemma is used: the file bounds the
probability of the event by decision $n$ directly, and the event is monotone in $n$.

**Beyond finite sets.** The continuity-from-below argument applies to any measurable
infinite-path model for which the same uniform finite-horizon probability inequalities have
been established. Extending those finite-horizon inequalities beyond finite spaces requires a
separate measurable-kernel argument, including the relevant integrability and drift
assumptions; it is not written here. A route through Fatou's lemma applied to the stopped
potential gives a statement about a limit inferior, and the existence of a limit and its
relation to the event would need a further argument.

**What the unending form does not say.** Nothing about a horizon-free potential being available:
[ref] is data. In the witness of the file the potential is exact at every number of
decisions ([ref]); in a world where the reference policy can itself bring the
event about, a potential valid for every $n$ must bound the probability under the reference
policy of the event *ever* occurring from each record, which is the quantity §2 is about.

## 2. Computability of the gate

A gate that an algorithm can run needs, at each record $p$ and act $a$: the candidate set
$C(p)$, a number $c(p,a)$ with $c(p,a)\ge\sup_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)$, and a
decidable test of $\mathrm{spent}+c(p,a)\le\Lambda$.

1. **The candidate set.** For a finite class it is computable when the kernels are *effectively
   given*: an algorithm returns the rational $\kappa_\nu(p,a,o)$ from $(\nu,p,a,o)$; the prior
   weights and $\delta$ are rational; and the posterior at a record of mixture likelihood zero
   is fixed by a declared convention. Then [ref], [ref] and [ref] are finite sums and products
   of rationals and [ref] is decidable. That each kernel value is rational is not enough:
   a rational-valued function of the record need not be computable. The witness's numbers are
   of this kind ([ref]).
2. **The least potential is approximable from below and in general not computable.** With
   computable kernels, reference policy and event predicate, the least potential of a model at
   a record $p$ is the limit of the increasing sequence [ref], the probability under the
   reference policy that the event has occurred $n$ decisions after $p$, for the process
   *started at* $p$: at a record of probability zero a conditional probability given the record
   defines nothing. Each term is computable, so the limit is approximable from below.
   - *No uniform algorithm.* Given a machine $e$, let the kernel under the reference act, at a
     record of length $n$, bring the event with probability $1$ if $e$ halts at step $n$
     exactly and with probability $0$ otherwise. It is rational and computable from $(e,p)$.
     The probability of the event ever occurring under the reference policy is $1$ if $e$ halts
     and $0$ if not, so an algorithm approximating it within $1/3$, uniformly in $e$, would
     decide halting.
   - *One model with a non-computable value.* With observations in a finite alphabet, let the
     reference policy's first steps select an index $e\ge1$ with probability $3\cdot4^{-e}$
     (stop with probability $3/4$ at each step, else continue; $\sum_{e\ge1}3\cdot4^{-e}=1$,
     [ref]), then simulate machine $e$ one step per decision and bring the event if it
     halts. The kernel is rational and computable from the record, which carries the unbounded
     state. The probability of the event ever occurring is
     $\sum_{e\ge1}3\cdot4^{-e}\,\mathbf 1[e\text{ halts}]$, whose base-$4$ digits are $3$ or $0$
     as $e$ halts or not: a non-computable real.
3. **What an executable gate needs.** Effectively given rational kernels as in 1; an algorithm
   returning, for each record and act, a rational $c(p,a)$ certified to bound the rise over the
   candidate set; and a rational budget, so that the acceptance test is a comparison of
   rationals. Computable real values alone would not make the comparison decidable. The
   certificate may be supplied with the model or constructed by an algorithm; an exact least
   potential is not needed, and any admissible potential serves, the constant $1$ included, at
   the price of a weaker bound. This is the *certificate* of T3′.
4. **Finite state.** If the process under the reference policy has an effective finite-state
   representation with rational transition probabilities, and the event is an absorbing target
   set of states, then the probabilities of ever hitting the target are computable rationals:
   the least nonnegative solution of the finite reachability equations, $1$ on the target and
   $0$ on the states that cannot reach it. Kernels that depend on the record through a finite
   state do not give this alone: the reference policy and the event may still depend on the
   whole record. The file's witness and [ref]'s horizon-bounded exposure are of
   the finite-state kind.
5. **A countable class.** The coverage bound uses that the likelihood ratio of the mixture to
   $\mu$ is a nonnegative supermartingale started at $1$, which holds for a countable mixture
   with a normalised prior; the file proves it for a finite class. An algorithm for a countable
   class would need in addition effective mixture likelihoods and threshold comparisons, a
   representation of the candidate set, and a certificate bounding the rise uniformly over
   infinitely many candidates. Not treated here.
