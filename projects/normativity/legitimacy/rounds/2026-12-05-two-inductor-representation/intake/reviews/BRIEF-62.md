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

**What we would like from you**

1. *Document 1, the theorem.* Is Theorem E1′ stated correctly and is it the right causal
   statement? Is anything in (a) or (b) ambiguous or too weak for the purpose in the context?
2. *Document 1, the proof.* Check Lemma 1, Lemma 2, steps (i)–(iv), and the computability of
   Λ. In particular: (a) the realised trader's strategy on day i may depend on earlier prices
   through an arbitrary computation (not continuously); is that harmless? (b) the proof applies
   the paper's argument for its Lemma 5.3.3 to a path-dependent sequence of traders — is the
   claim that this argument uses nothing of the enumeration but an index correct? (c) are the
   budgeter's guarantees really valid for a deductive process that is not computable, not
   fixed in advance, and possibly inconsistent at some stage? (d) does the price-selection
   bound hold with the strategies as constructed? (e) is "exploits" being applied to the right
   object (the realised sequence along the run)?
3. *Document 1, the test traders (its §5) and the corollary.* Is the argument that the test
   traders belong to the class convincing? What exactly remains to be shown for gap (G1), and
   how serious is it? Are conditions (R1)–(R4) the right ones?
4. *Document 1, the confidence table.* For each row, do you agree with its class? Name any step
   classed too confidently.
5. *Document 2.* Check the proof (the maximal inequality, Kronecker's lemma, the treatment of
   the random selected count, measurability). Is "almost surely on the event that infinitely
   many episodes are selected" the right form, and is anything missing to feed the
   machine-checked theorem's hypotheses?
6. *Document 3.* Check the passage from every finite horizon to "ever", and the remark on
   computability.
7. *Overall.* Is document 1 a confident existence proof? If not, list what stands between it
   and one, in order of importance. Point out every error and overclaim in the three documents.

Where you find a gap, write the statement or argument you would put in its place.

---

# Document 1

# E1′: a market for a causally generated record

**Standing.** Proofs on paper. No machine has checked them and no outside reader has read them.
Provenance [ref]. Nothing here is a registered claim. Written to be checked with the paper
open: Garrabrant, Benson-Tilsen, Critch, Soares, Taylor, *Logical Induction*, arXiv 1609.03543v5,
§3 and §5; "the paper" below. "The library" is the pinned checkout under
[ref], paths [ref] relative to it. §9 says what
was read. [ref] beside this file is "the representation". All names are
provisional.

Days are indexed as in the paper, from $1$; the library indexes from $0$, so its day $n$ is the
paper's day $n+1$ and its error allowance [ref] $=2^{-(n+1)}$ is the paper's
$2^{-n}$.

## 1. Definitions

Sentences, worlds, $\mathcal{PC}(D)$, expressible features, $n$-strategies, traders and
exploitation are the paper's Definitions 3.2.2, 3.2.3, 3.4.3, 3.4.4, 3.4.5, 3.5.1; in the
library [ref], [ref], [ref], [ref], [ref], [ref],
[ref] ([ref], [ref]). A **trader** is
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
selection indicator made a step of its own; [ref] needs it fixed before the coin.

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
a trader in the sense of Definition 3.4.5 and a library [ref].

**(D3) Environments.** An **environment** supplies the initial stage $D_1$, the outside
randomness (the selection draws and coins of the representation's §1 and whatever else it
uses), and a rule that at step 6 of each day $n$ gives the finite set $E_n$ as a function of
everything generated so far: all stages, prices, proposals, selection indicators and coins,
revealed or not, and its own randomness. The rule need not be computable. It is asked:

- (E-a) every $D_n$ is propositionally consistent;
- (E-b) every record atom of episode $k$ has its literal in $D_{d_{k+\Delta}}$;
- (E-c) the literals of $\mathrm{Prop}$, $\mathrm A$, $\mathrm R$, $\mathrm{In}$, $\mathrm{Run}$,
  $\mathrm{Exec}$ agree with his proposals, the indicators, the coins and the schedule;
- (E-d) the coin is as in [ref] (H1) and (H2).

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
([ref] asks [ref], which a causally generated $D$ need not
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
  the infimum of the empty set read as $1$ (the library's convention, [ref]).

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
all $n$. Library: [ref], [ref], [ref],
[ref], [ref] ([ref]), the
last stated for every [ref] and every [ref].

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
$b$. Library: [ref], [ref],
[ref] ([ref]), each for an arbitrary
[ref] and an arbitrary [ref], with no computability hypothesis.

*What the proofs use of $D$.* That the sets are finite, and that they are nested: in part 2 the
denominator $b+\mathbb W(\sum_{i\le n-1}T_i)$ is positive for $\mathbb W\in\mathcal{PC}(D_n)$
because the first clause failed at $m=n-1$ for the worlds of $\mathcal{PC}(D_{n-1})$ and
$\mathcal{PC}(D_n)\subseteq\mathcal{PC}(D_{n-1})$ (the library's proof invokes [ref] at this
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
[ref], [ref], [ref]). So $B^{b,k}_n$ is a function
of the observation, is an $n$-strategy, and is continuous in the prices of day $n$. The paper's
clause is "for some $m<n$", and the library's [ref] scans [ref]: neither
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
$n$-strategies. Library: [ref], [ref], [ref],
[ref] ([ref]).

*What changes.* The strategies $S^k_i$, $k\le i\le n$, are read off the observation: the firm on
day $n$ evaluates each constituent trader's earlier strategies on the observations of the
earlier days, which are sub-sequences of the day's own. $C_n$ is computed from their syntax.
Hence $F_n(D_{\le n},Q_{<n})$ is a function of the observation, a finite sum of $n$-strategies,
and continuous in the prices of day $n$. The library's [ref] is this object for its
own enumeration [ref], which reads no record; the form with an arbitrary sequence
of traders is not in the library.

### 3.4 (iv) No trader of the class exploits

Fix an infinite stage sequence $D$, $P=\Lambda[D]$, $\bar T^k=T^k[D,P]$, $\bar F=(\bar F_n)_n$.
Suppose $\bar T^k$ exploits $P$ relative to $D$.

1. *The gated trader exploits.* $\bar S^k$ ($\bar T^k$ silenced before day $k$) satisfies
   $\mathbb W(\sum_{i\le n}\bar S^k_i(P))\ge\mathbb W(\sum_{i\le n}\bar T^k_i(P))-\sum_{i<k}\lVert\bar T^k_i(P)\rVert_1$
   for every $n$ and world; the subtracted term is one finite number. (Paper, proof of 5.3.3;
   library [ref].)
2. *Some budgeted version exploits.* By part 3 of 5.2.2 there is $b$ with
   $\bar B^{b,k}$ exploiting $P$ relative to $D$.
3. *The firm exploits.* For every $n$ and $\mathbb W\in\mathcal{PC}(D_n)$,
   $\mathbb W(\sum_{i\le n}\bar F_i)-2^{-k-b}\,\mathbb W(\sum_{i\le n}\bar B^{b,k}_i)=\sum_{(k',b')\ne(k,b)}2^{-k'-b'}\,\mathbb W(\sum_{i\le n}\bar B^{b',k'}_i)\ge\sum_{k',b'}2^{-k'-b'}(-b')\ge-2$,
   by part 2 of 5.2.2 for each $(k',b')$. So $\bar F$'s plausible worths are bounded below and,
   with $\bar B^{b,k}$'s, unbounded above. (Paper, proof of 5.3.3; library
   [ref], [ref].)
4. *It does not.* By (1), $\mathbb W(\sum_{i\le n}\bar F_i(P))\le\sum_{i\le n}2^{-i}<1$ for every
   $n$ and every world. (Paper, Lemma 5.1.3 and Theorem 5.4.2; library
   [ref], [ref] in [ref].)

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
is stated for "any deductive process". The library: [ref] has the fields [ref] and
[ref] and no other; [ref] is a separate predicate, used in
[ref] and to obtain [ref];
[ref] takes an arbitrary [ref].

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

**Remark (traders that read no record).** For the library's class [ref], whose
traders see only the day, the corresponding statement follows from declarations of the library
and a short argument that is not itself in the proof assistant: [ref] holds for
every [ref]; and [ref] depends on [ref] only through the stages up to
day $n$, by [ref] (the bounded recurrence over a stage table
succeeds for every table) with [ref] and [ref]
(its result is the list of [ref] for any [ref] agreeing with the table on the days
computed), in [ref]. The test traders of §5 are not in that class.

## 4. The seven checks

The representation's list under E1′, in its numbering.

### 4.1 The enumeration and its syntactic guarantees

*The paper.* Proposition 5.3.1: from an enumeration of pairs (machine, polynomial), the trader
$\mathrm{ECT}(M,f,\cdot)$ runs $M(n)$ for $f(n)$ steps and returns its output if that is a valid
$n$-strategy and $0$ otherwise; every index is an efficiently computable trader and every such
trader occurs. Library: [ref], [ref],
[ref] ([ref]); validity, the rank
bound included, is enforced by [ref] ([ref]), which returns
the empty strategy on anything else.

*What changes.* The machine has the oracle of (D2). *Proof.* Each index is total by the clock
and the decoder's fallback, and its output is an $n$-strategy by the decoder's validation;
the class is by definition the set of indices, so coverage has nothing to prove. No machine
model for the oracle is fixed here beyond (D2).

### 4.2 Continuity in the current prices, the observation fixed

*The paper.* Definitions 3.4.1 and 3.4.3: an expressible feature is continuous; the proof of
5.1.1 uses continuity in the valuation of day $n$ with $\mathbb P_{\le n-1}$ fixed. Library:
[ref], [ref].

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
[ref], on [ref].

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

This is the statement [ref] uses, at its hypothesis on $x_k$. If the tie-break of
$\alpha$ is randomised, its randomness is drawn before step 3 and the conclusion stands with
$\sigma(D_{\le d_k})$ enlarged by it.

## 5. The test traders are in the class

The test traders are, for each family [ref] among [ref], [ref], [ref] of
[ref], each side [ref], account [ref] and rational [ref] in $(0,1/6]$, the trader
[ref] of [ref]. On a day
that is no forecast day it trades nothing. On day $d_k$ with $k\equiv j \pmod{\texttt{lag}+1}$
it trades the $2\,\texttt{mesh}\,k$ entries of [ref], each coefficient
multiplied by [ref] times [ref]. [ref] is the product over $k'<k$ of
$1+\varepsilon\cdot$ [ref]: an expressible feature of the prices of the days
$d_{k'}$, in which the realised truth values of the sentences of episode $k'$ occur as the
constants $0$ and $1$. The unit coefficients ([ref], [ref] of [ref]) have a size
independent of $k$ and contain the constant $\eta_k^{-1}$.

**What the trader must read, and when.** Only the truth values in [ref]: for each
earlier episode $k'$ of the same account, so $k'\le k-\texttt{lag}-1$, whether $\psi_{k'}$ holds
and, where it does, whether each threshold $\phi_{k',t}$ holds. They are available on day $d_k$
when the record atoms occurring in $\psi_{k'}$ and $\phi_{k',t}$ have their literals in
$D_{d_{k'+\texttt{lag}+1}}\subseteq D_{d_k}$:

| family | condition $\psi_k$ | thresholds $\phi_{k,t}$, $t<$ mesh | literals needed by day | lag |
|---|---|---|---|---|
| [ref] | $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$ | "$\tilde S_k>t/M_k$" | $d_{k+\Delta}$ | $\Delta-1$ |
| [ref] | $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | $\Lambda^{j,t}_{k+s}$, mesh $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |
| [ref] | $\mathrm R_k$ | $\Lambda^{j,t}_{k+s}$, mesh $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |

This is (E-b). The trader obtains each value by two queries per atom, for the atom and its
negation in $D_{d_k}$. The first row needs threshold atoms of the normalised score
$\tilde S_k$ itself: thresholds of $V_k$ on the grid $t/M_k$ together with $N_k$ do not
determine them.

**The resource bound.** No rational stake is ever computed by the trader: the stake is the
feature [ref], written out, and evaluated by the market. So the bit-size of the settled
wealth as an exact rational, for which no polynomial bound is available (it is a product of $k$
factors in prices whose size the price search does not bound), does not enter, and no rounding
of the stake is needed; the the proof assistant test traders are the traders of the class as they stand. What grows is the
size of the written feature. Counting constructors, with $c_0$ a bound on the unit
coefficients: [ref] of episode $k'$ has size at most $2M_{k'}(c_0+5)$, [ref] at most
$w_k:=1+\sum_{k'<k}(2M_{k'}(c_0+5)+4)$, and the day-$d_k$ strategy, in which [ref] is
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
writes the entries of [ref] by (R2), (R3). Its output is the same list of
pairs as the the proof assistant definition's, because that definition is a syntactic recursion in the same
data. The polynomial clock is chosen above the count.

*Gaps.* (G1) The count above is of feature constructors and constant bit-lengths. That the
emission is polynomial-time in the paper's exact encoding of strategies, or the library's
([ref], through [ref] and [ref]), was not checked; the the proof assistant file's own
header lists "that any test trader is efficiently computable" as not proved. (G2) [ref]
allows each family its own forecast days; here all share $d_k$.

## 6. Corollary

**Corollary 5.** Let the coupled run use $\Lambda$ of Theorem E1′, the adviser's rule of the
representation's §1, floors $\eta_k=2^{-k}$, meshes $M_k\to\infty$ with (R1) to (R3), and an
environment satisfying (E-a) to (E-c). Along every realisation, with the families of the table
of §5, [ref] the run's prices, [ref] the run's stage sequence and the record sequences read off
the record, the fields and hypotheses of [ref] and [ref] that are not conditions on
the record hold, given Proposition 4:

| field or hypothesis | how it is met |
|---|---|
| [ref], [ref], [ref]: [ref] | belief states take values in $[0,1]$ |
| [ref], [ref], [ref]: [ref] | $\sum_k2^{-k}\le2$ |
| [ref], [ref], [ref] | $M_k\to\infty$, the same mesh for every slot |
| [ref], [ref], [ref] | Theorem E1′ (a), with Proposition 4 identifying each test trader with a realised trader of $\mathcal C$ |
| [ref], [ref] of [ref] | his rule proposes only admissible slots and one within $\varepsilon_k$ of the best admissible by $g_k$; [ref] is the R-conditioned forecast at the reference slot and the A-conditioned one elsewhere, as in §1 |
| [ref], [ref] of [ref] | definitions of $\bar\varepsilon$, $\bar\alpha$; they exist when the tolerances are bounded |

The remaining ones are conditions on the record or the coin: [ref] (E-b, with the lags of
§5) and [ref] (E-a); [ref], [ref], [ref], [ref], [ref], [ref] (E-c and the
schedule); [ref], [ref], [ref] (the threshold atoms mean what they say); the
ranges of [ref], [ref], [ref]; [ref] (his proposal is executed infinitely often); and [ref], [ref], [ref]
of [ref], which by [ref] hold with probability one on the event that infinitely many
episodes are selected.

**Not met as stated.** (1) [ref], [ref], [ref] rest on Proposition 4 and so on gap (G1). (2)
[ref] needs threshold atoms of $\tilde S_k$ in the record (§5); the representation's §1
says only that $V_k$ and $N_k$ are "recorded the same way". (3) [ref], [ref], [ref] hold almost
surely and on an event, not along every realisation; so T1's conclusion for the coupled run is
an almost-sure statement on that event, while [ref], [ref], [ref] hold surely.

## 7. Confidence

| step | class | the gap, or what the class rests on |
|---|---|---|
| (i) price selection | routine by the paper | 5.1.1 to 5.1.3; the bound is over all worlds and mentions no deductive process |
| (ii) budgeting | proved here | Lemma 2; 5.2.2 itself is the paper's, for any trader and any nested finite sets |
| (iii) the firm | routine by the paper | 5.3.2, with the strategies read from the observation; the library's [ref] is for its own enumeration only |
| (iv) no exploitation | proved here | Lemma 1, then the proofs of 5.3.3 and 5.4.2 for one fixed $(D,P)$. Rests on reading the proof of 5.3.3 as using nothing of the enumeration but an index; 5.3.3 as stated is for the paper's enumeration, and no the proof assistant declaration covers an arbitrary sequence of traders |
| check 1, enumeration | proved here | by definition, total by the clock and the decoder; no oracle machine model fixed beyond (D2) |
| check 2, continuity | routine by the paper | Definitions 3.4.1, 3.4.3; the observation is fixed during the day |
| check 3, budgeting on the revealed process | proved here | Lemma 2 and the reading of (5.2.1): no stage after $D_n$ |
| check 4, no future entry in price selection | proved here | $\Lambda$ is defined by recursion on the length of $D_{\le n}$ |
| check 5, resource convention | argued, with the gap named | the convention is declared; computability of $\Lambda$ is argued from the paper's proofs of 5.1.2, 5.2.1, 5.3.2 with the stages as input and is not proved against a machine model; no time bound for the market |
| check 6, order within a day | proved here | induction on the day; the selection indicator added as a step before the coin |
| check 7, measurability | proved here | Lemma 3; countability of $\mathcal O$ |
| test traders in the class | argued, with the gap named | (G1): polynomial-time emission checked by counting constructors, not in the paper's or the library's encoding. Needs (R1) to (R4); a mesh super-polynomial in the forecast day fails (R2) |
| corollary | argued, with the gap named | inherits (G1); [ref] needs score threshold atoms the representation does not name; [ref] and the divergence of the two counts are almost sure on an event ([ref]), not sure |

## 8. What this does not establish

- That the market is a logical inductor in the library's sense, or satisfies any property of the
  paper's §4 that is proved from traders outside $\mathcal C$ or from a computable process.
- Anything in the proof assistant. The only kernel-checked existence statement near this one is the Remark of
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
[ref] whole; [ref], the declarations named above
and their docstrings; [ref] whole; [ref],
[ref], [ref], [ref], [ref],
the module docstrings and the statements and proofs of the declarations named above.
[ref] and [ref]: the docstrings and the definitions of [ref],
[ref], [ref], [ref] and [ref].

Not read: the paper's Appendix A.2 (the grammar of expressible features), its Theorem 3.6.1,
§4 and §7.3, which are cited here only through [ref] §1 or not at all;
[ref] and [ref]; the proofs in the library
files beyond the declarations named. Every paper label and declaration name above was checked
against its source in this session.


---

# Document 2

# (B4) from the coin: the schedule is balanced with probability one

**Standing.** Proofs on paper. No machine has checked them and no outside reader has read them.
Provenance [ref]. Nothing here is a registered claim. The setting is the coupled run of
[ref] (D1) to (D4), and the one fact taken from that file is its Lemma 3
(measurability, §4.7). The probability used is elementary and proved here in full: no theorem is
cited by a label. All names are provisional.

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
$\mathcal H_k$-measurable. The selection probability $p_k\in[0,1]$ is fixed before the proposal
and is $\mathcal H_k$-measurable; it may depend on the whole past. $s_k\le e_k$ and
$\Pr(s_k=1\mid\mathcal H_k)=e_kp_k$.

**(H2) The coin.** $\Pr(C_k=1\mid\mathcal F_k)=\tfrac12$ on $\{s_k=1\}$.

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
[ref] (for every $C$ the counts [ref], [ref] are eventually at least $C$). The
coordinates are finitely many, so with probability one, on $\{N_n\to\infty\}$, [ref] holds for
every $i$ together with [ref] and [ref]. This is the representation's "balanced" over the
weightings "selected" and "selected, times his reference forecast at coordinate $i$".

*The measurability the forecast needs.* $x_k$ must be $\mathcal F_k$-measurable and in $[0,1]$.
It is in $[0,1]$ as an average of capped ratios of nonnegative prices. By [ref]
Lemma 3 it is a function of $D_{\le d_k}$, hence $\sigma(D_{\le d_k})$-measurable, and
$\sigma(D_{\le d_k})\subseteq\mathcal H_k\subseteq\mathcal F_k$. The reason is the within-day
order: the forecast of episode $k$ is computed from the prices of day $d_k$, which are fixed
before the coin of episode $k$ is tossed and are a function of what was revealed before them.
Nothing is assumed about how he computes.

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
$\mathcal F_{k'}$-measurable. Three things would break the proof, and the within-day order
excludes each: a selection indicator fixed after the coin (then $b_k$ and $s_k$ are not
$\mathcal F_k$-measurable, and selecting only where the coin shows A makes every count
one-sided); a forecast computed after the coin; a coin whose bias depends on the past.

The selection probability plays no part in Theorem B beyond $s_k$ being fixed before the coin:
$p_k$ may depend on the past in any measurable way, may vanish, and need not be known to him or
hidden from him. It matters only for whether $N_n\to\infty$.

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
- **T1's other count.** That his proposal is executed infinitely often ([ref]) is a condition on
  the record and does not follow from the coin.
- **A statement along every realisation.** The conclusion holds outside a null set of the
  outside randomness, in contrast with [ref] Theorem E1′, which holds along every
  realisation.
- **Weights not fixed before the coin, and all weights at once.** The theorem is for each
  $\mathcal F$-adapted sequence $x$ separately, hence for countably many together; it fails for
  $x_k:=C_k$.
- **A rate**, and anything about the density of the selected episodes.
- **(H2) under a smaller $\sigma$-algebra.** If fairness is assumed only given the revealed
  prefix, the sums above are not adapted. With every kind revealed within $\Delta$ episodes,
  the episodes of each residue class modulo $\Delta$ would give a martingale for the revealed
  filtration; that argument is not written out here.
- **That a physical coin satisfies (H2).** (H0) to (H2) are the model of the coin.


---

# Document 3

# T3′ for an unending horizon, and the computability of the gate

**Standing.** Proofs on paper. No machine has checked them and no outside reader has read them.
Provenance [ref]. Nothing here is a registered claim. The finite statements used are
declarations of [ref] ([ref] has
their register); "the file" below. T3′ is an additional probabilistic model and no consequence
of logical induction. All names are provisional.

## 1. From "for every $n$" to "ever"

**Setting.** That of the file: finite sets $O$ of observations, $A$ of acts, $M$ of models and
$B$ of bookkeeping states; a [ref] $W$ with kernels $\kappa_\nu(p,a,\cdot)$ and a listed event
$E$ on executed records that is closed under extension; a [ref] $P$; a candidate-set map
$C$; a [ref] $U$; a [ref] $c$ for $(U,C)$; a budget $\Lambda\ge0$ with
[ref]; a model $\mu$ and a bookkeeping state $b$.

**(O1) The measure.** $\Omega:=(A\times B\times O)^{\mathbb N}$ with the product
$\sigma$-algebra. For each $n$ the protocol and the kernel of $\mu$ define a probability $\Pr_n$
on $(A\times B\times O)^n$: the weight of a sequence is the product over its steps of
$P.\mathrm{step}(p,b)(a,b')\cdot\kappa_\mu(p,a,o)$, $p$ the executed record and $b$ the
bookkeeping state before the step. Both factors sum to $1$ over the step's outcomes ([ref],
[ref]), so $\Pr_{n+1}$ has marginal $\Pr_n$ on the first $n$ steps. The spaces are
finite, so by Kolmogorov's extension theorem there is a unique probability $\Pr_\mu$ on $\Omega$
whose marginal on the first $n$ steps is $\Pr_n$ for every $n$. Kolmogorov's theorem is cited
and not proved here.

**(O2) The finite quantities are probabilities of cylinder events.** Let $p_n(\omega)$ be the
executed record after $n$ steps, $E_n:=\{\omega:E(p_n(\omega))\}$ and
$X_n:=\{\omega:\mu\notin C(p_m(\omega))\text{ for some }m\le n\}$. By induction on $n$, unfolding
the recursions [ref] and [ref] of the file one step at a time:
$$\Pr_\mu(E_n)=\texttt{prob}\ P\ \mu\ n\ []\ b,\qquad \Pr_\mu(X_n)=\texttt{pexcl}\ W\ P\ C\ \mu\ n\ []\ b .$$
For the second, the recursion takes the value $1$ at a record where $\mu\notin C$ and otherwise
averages over the next step, which is the probability of the union over $m\le n$ decomposed by
the first step. This identification is argued here and is in no the proof assistant declaration.

**(O3) Monotone limits.** $E$ is closed under extension ([ref]), so $E_n\subseteq E_{n+1}$;
$X_n\subseteq X_{n+1}$ by definition. Put $E_\infty:=\bigcup_nE_n$ ("$\mathcal E$ ever") and
$X_\infty:=\bigcup_nX_n$ ("$\mu$ is ever excluded"). By continuity of a probability along an
increasing union,
$$\Pr_\mu(E_\infty)=\lim_n\Pr_\mu(E_n)=\sup_n\Pr_\mu(E_n),\qquad \Pr_\mu(X_\infty)=\sup_n\Pr_\mu(X_n).$$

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

**Where Fatou's lemma enters, and why it does not here.** The representation's proof route for
T3′ stops the process $Y_k:=U_{\mu^\ast}(h_k)-\sum_{j<k}r_j$ at the first exclusion time $\tau$,
obtains $\mathbb E[Y_{k\wedge\tau}]\le Y_0$ for every $k$, and passes to $k\to\infty$ by Fatou
applied to $Y_{k\wedge\tau}+\Lambda\ge0$. That step is needed when the conclusion is read off a
limit of the stopped potential. In the file the induction bounds the probability of the event
by decision $n$ directly, the event is monotone in $n$, and continuity from below suffices. In
a model with infinitely many observations or models the same two steps go through once the
potentials and charges are measurable and the kernel expectations exist: the finite induction
becomes the supermartingale inequality for $Y_{k\wedge\tau}+\mathbf 1[\tau\le k]$, and (O3) is
unchanged. That general form is not written out.

**What the unending form does not say.** Nothing about a horizon-free potential being available:
[ref] is data. In the witness of the file the potential is exact at every number of
decisions ([ref]); in a world where the reference policy can itself bring the
event about, a potential valid for every $n$ must bound the probability under the reference
policy of the event *ever* occurring from each record, which is the quantity §2 is about.

## 2. Computability of the gate

A gate that an algorithm can run needs, at each record $p$ and act $a$: the candidate set
$C(p)$, and a number $c(p,a)$ with $c(p,a)\ge\sup_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)$.

1. **A finite class with rational kernels: the candidate set is computable.** [ref], [ref] and
   [ref] are finite sums and products of rationals, so [ref] is decidable for rational
   $\delta$ and prior weights. The witness's numbers are of this kind ([ref]).
2. **A finite class does not make the potential computable.** The least potential of a model is
   $U^{\min}_\nu(p)=\Pr_\nu(\mathcal E\text{ ever}\mid p,\text{reference policy})$, the limit of
   the increasing sequence [ref]. Each term is computable; the limit is a real that is
   approximable from below. For kernels that depend on the whole record in a computable way no
   algorithm computes it from the description of the kernel: let the reference act at a record
   of length $n$ bring the event with probability $2^{-n}$ if a given machine halts in exactly
   $n$ steps and $0$ otherwise; then $U^{\min}([\,])>0$ exactly when the machine halts, so an
   algorithm deciding whether a charge of $0$ is valid, uniformly in the machine, would decide
   halting. So an exact charge is in general not available to an algorithm, and a certified
   upper bound has to be supplied with the model: it is the *certificate* of T3′. Any $U\ge U^{\min}$ that is superharmonic, is $1$ on the event and has
   computable one-step expectations serves, the constant $1$ included, at the price of a weaker
   bound.
3. **Finite state.** If each kernel depends on the record only through a state in a finite set
   with rational transition weights, $U^{\min}_\nu$ is the least nonnegative solution of a finite
   linear system with rational coefficients and is a computable rational. This is the case of
   the file's witness and of [ref]'s horizon-bounded exposure.
4. **A countable class.** The coverage bound uses only that the likelihood ratio of the mixture
   to $\mu$ is a nonnegative supermartingale started at $1$, which holds for a countable mixture;
   the file proves it for a finite class. With infinitely many candidates the supremum in the
   charge is over an infinite set and a certificate must bound it uniformly. Not treated here.
