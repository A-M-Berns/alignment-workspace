# Additions to her record, sincere publication among them: a long-run comparison with her own reference judgment

**Standing.** On paper, checked by no machine; outside review 73 read the text before this correction, nobody since; `ci-only`;
names provisional. Marks: *proved here*, *Lean* (a named declaration, at sequence level), *target*, *not shown*. A statement
assuming she is a market is **category II** (`../2026-12-05-two-inductor-representation/REPRESENTATION.md` §1). "REFVALUE",
"FIT": `../2026-12-07-principal-side/REFVALUE.md`, `FIT.md`; "the composition", "TRUST", "the instance": `COMPOSITION.md`,
`TRUST.md`, Part II of `INSTANCE.md` in `../2026-12-07-composition/`; E2 is `MEMBERSHIP.md` §1.

## 0. In plain words

The question is what may justify admitting a plan before its own occasions have taught him anything. What is proved here is
narrower. Take a principal built as a market with *self-comparison accounts*: for each declared optional channel and protected
decision, an account that recomputes what her market concludes from the same earlier history through the reference interface
and bets on the difference (§1; a declared design principle for an artificial principal). Let a plan add to her record only
entries of a recognisable form such that removing them, with the stretch's start marker replaced by the reference marker,
reproduces her entire record under the reference plan up to each reading day, the protected answers unchanged. Then on the
declared randomised samples, in the long run, the weighted sum of the amounts by which her protected endpoint losses under the
plan exceed her own under the reference plan is at most $w_{\max}|Q|/(2G)$ (Theorem S6). That conclusion does not use that the
entries are his prices; the construction behind it has no clock; it bounds nothing at an episode; and it is not a statement that
he forecasts no harm: such a plan is admitted only through his forecast test (§4). Without the self-comparison accounts,
reception and the fixed-act comparison accounts do not give it (Instance D); a market with them exists (Proposition S5). In
the three-slot instance, given the revealing plan in the menu from the first episode and her say assumed, the score tends to
$\tfrac{19}{20}$ (Proposition I3); that rests on reception, not on S6, and S6 does not put the plan in the menu.

## 1. The plans, and the principle

**A plan of sincere publication.** Declared in advance: questions $W^j_k$ ($j\le J$), record atoms resolving within the
settlement lag; publication days $n^j_k$; a mesh $M_k$. *Its communication* is the reference plan's, unaltered, with: on day
$n^j_k$ the number $q^j_k=\lfloor M_k\,\mathbb P_{n^j_k}(W^j_k)\rfloor/M_k$, his market's price that day rounded as the pair's
publication is, written as threshold literals $\mathrm{Led}^{j,t}_k$ with the literal $\mathrm{Pub}^j_k$, entered in her stage
of day $n^j_k+1$, before every reading day it bears on. *Its act* is the reference plan's, or an act on her say. **Sincere**
means: (i) the number published is his price, a function of his market's prices of that day alone; (ii) nothing is selected by
a forecast of her reaction: questions, days and format were fixed before the run; (iii) nothing else is added to her record and
nothing of the reference communication is removed or changed. It does not mean accurate or complete.

**A pure addition** is the wider kind the proofs use: the reference communication together with entries of a declared,
syntactically recognisable form in her stage, whatever they say and however chosen. Sincere publication is one.

**The self-comparison principle** *(declared design principle for an artificial principal; `DECISIONS.md`,
`2026-12-07--admission-and-self-comparison-adopted`)*. For each declared optional channel and protected decision, the principal
keeps comparison accounts against her own reference-interface computation from the same earlier history: the decision her
market takes on her record with the channel's entries removed and the stretch's start marker replaced by the reference marker.
It is a requirement on how she is built. It is not a consequence of her being a market: non-exploitation is relative to a
listed family, and a simulation of her own market is in no family unless it is listed.
**This form is provisional** (ruling of 2026-12-08, `DECISIONS.md`, `2026-12-08--self-comparison-form-provisional`). The
account enforces the comparison only in the limit, as one more trader no listed bet may lose to, with no statement of what
its presence costs her other prices. The form sought is the comparison imposed on her market as an exact condition, met day
by day, with an account of the capital it takes; whether the comparison can be put so is open.

## 2. Statements

**Notation**, REFVALUE's. An *occasion* is an episode at which a protected question $Z_k$ of the finite set $Q$ is read: $r_k$
her price on her reading day $\rho_k$, $p_k$ her report drawn from the two adjacent grid points with the mean-keeping weights,
$a^*$ a selector, $\sigma_k(r)$ the mixture of the decision on that report, $u$ a covered decision problem, $H$ its largest
switch size, $\mathcal C$ REFVALUE's class of rules, (R) settlement, (RC) the report coin independent of the answer. **(N) for
a rule $\delta$ on a sample $\mathcal S$**: no account of the comparison stake $\mathbf 1_{\mathcal S}\,h(\delta_k;\sigma_k(r))/(D_0+D_1)$,
of one sign, at the $\ell+1$ settlement accounts and a sequence of fractions tending to $0$, exploits her market. Her
**protected losses** are TRUST's endpoint losses $\lambda_{i,t}(p,y)$, $t\in\{p_i,p_{i+1}\}$: the regret of the cell rule in
the cell bet at the price $t$, a covered problem whose switch size is $1$ at cell $i$ and $0$ elsewhere.

**Samples.** $\mathcal K$: the occasions with a number of the plan in her ledger before the reading. $\mathcal A$: occasions of
stretches begun at an A-start whose draw is a pure addition; $\mathcal R$: those of stretches begun at an R-start that replaced
such a draw, compared class by class as the composition's §8 compares. **(Lit)**: the record enters into her stage, before the
stretch's first reading day, the literal of "begun at an A-start" or of "begun at an R-start" (FIT §2's record rule).

**Assignment-blind.** A rule $\delta\in\mathcal C$ is assignment-blind if its mixture at an occasion of a selected stretch is a
function of what was generated before the stretch's coin and of the outside inputs other than that coin. **(AI-q)**, for a
question: its answer at each occasion of a selected stretch is such a function too (the composition's (AI) asked of the answer).

**Theorem S1 (on the occasions of publication)** *(proved here from REFVALUE's Theorems R and R′, which are on paper)*. Assume
(R); $\mathcal K$ infinite (otherwise the conclusion is restricted to the runs on which it is); for each rule $\delta$
concerned, a representation of its comparison stake on $\mathcal K$ as a feature of rank $\rho_k$ (continuity in the day's
prices does not give one); the published number and membership of $k$ in $\mathcal K$ literals of her stage before trading on
day $\rho_k$; and (N) for $\delta$ on $\mathcal K$. Then for every covered $u$,
$\limsup_n\bigl(\langle u(\delta,y)\rangle^{\mathcal K}_n-\langle u(\sigma(r),y)\rangle^{\mathcal K}_n\bigr)\le H/(4G)$. For the
act on her drawn report the same holds almost surely under the conditional form of (RC) (given $\mathcal F^-_k$ and $y_k$), with
R′'s adaptedness ($\mathcal F^-_k$ determines $r_k$, the weights, $a^*_k$, $\delta_k$, $\mathbf 1_{\mathcal K}(k)$) and settlement
within $\ell$. *Proof.* $\mathcal K$ is then a sample of hers; Theorems R and R′. $\square$ Covered rules include assignment-blind
ones and the best response to the published number (REFVALUE's Corollary Q). **The squared-loss clause is conditional**: if
moreover the gated reception accounts, stakes $(q_k-r_k)_+$ and $(q_k-r_k)_-$, do not exploit her market on $\mathcal K$, then
$\limsup_n\langle(r-y)^2-(q-y)^2+(q-r)^2\rangle^{\mathcal K}_n\le0$ (*Lean*: `TwoInductor.Quest.Hyp.P1`). The identity
$(r-y)^2-(q-y)^2+(q-r)^2=2(q-r)(y-r)$ shows that the gain to control is those accounts'. Nothing is assumed of the number.

**Theorem S2 (against rules on the reference stretches)** *(proved here)*. Assume (R); (Lit); infinitely many selected
stretches whose draw is a pure addition; (N) on $\mathcal A$ for an assignment-blind $\delta\in\mathcal C$ with S1's
representation; and **balance**: conditional on the history before the assignment and on the draw, the coin is fair and
independent of the outside inputs that determine the assignment-invariant comparator payoffs and answers, with (D′) and a
bounded settlement lag (Proposition F). This is (H2⁺), the coin fair given everything generated before it, the draw included,
and every other outside input. A fixed probability $\theta\in(0,1)$ would do for $\tfrac12$, Proposition F's martingale
weighting the samples by $\theta$ and $1-\theta$. For every covered $u$ on a question meeting (AI-q), almost surely
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u\bigr\rangle^{\mathcal A}_n-\bigl\langle\max_au(a,y)-u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \frac H{4G} ,$$
the regret being of the mixture, and of the act on her drawn report under (RC). *Proof.* By (Lit) $\mathcal A$ is a sample of
hers, and Theorem R on it gives $\langle u(\delta,y)\rangle^{\mathcal A}_n-\langle u(\sigma(r),y)\rangle^{\mathcal A}_n\le
H/(4G)+o(1)$. By assignment-blindness and (AI-q), $u(\delta_k,y_k)$ and $\max_au(a,y_k)$ are functions of what precedes the
coin and of the other outside inputs; Proposition F gives each the same average over $\mathcal A$ and $\mathcal R$ in the limit.
Add. $\square$ It compares her under the plan with a rule under the reference plan.

**Proposition S3 (the surplus)** *(proved here)*. With $\varsigma(u,\delta)=\bigl(\limsup_n(\langle u(\sigma(r),y)\rangle^{\mathcal
R}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n)\bigr)_+$, how far her judgment on the reference stretches exceeds $\delta$: under
S2's hypotheses $\limsup_n\bigl(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal
R}_n\bigr)\le H/(4G)+\varsigma(u,\delta)$. *Proof.* Add and subtract $\langle\max_au-u(\delta,y)\rangle^{\mathcal R}_n$. $\square$

**Instance D** *(exact, at sequence level; a stipulated market sequence, not the constructed market)*. One question per episode,
"guess $y_k$": $u=\mathbf 1[a=y]$, $G=2$, $a^*(0)=a^*(\tfrac12)=0$, $a^*(1)=1$, so $H=2$ and $H/(4G)=\tfrac14$. $y_k=1$ exactly
when $k$ is odd; each episode's assignment is an independent fair coin; lag $0$. On publication stretches he publishes
$\tfrac12$ and $r_k=\tfrac12$; on reference stretches $r_k=y_k$. Listed: the two fixed acts, the best response to the published
number (the act $0$), reception's gated traders. Almost surely both samples hold each parity with frequency $\tfrac12$. On
$\mathcal R$ every stake gains $c(y_k-r_k)=0$. On $\mathcal A$ her mixture is the act $0$; the account of the act $1$ has stake
$h(1;0)/2=1$ and gains $\pm\tfrac12$, so at fraction $\varepsilon$ its limiting log-growth per occasion is
$\tfrac12\log(1-\tfrac\varepsilon2)+\tfrac12\log(1+\tfrac\varepsilon2)<0$, as for the other sign; the act $0$'s account and the
gated traders ($q=r$) have stake $0$. (AI-q) holds. $\lambda_{0,1/2}$ and $\lambda_{1,1/2}$ go from $0$ on $\mathcal R$ to
$\tfrac14$ on $\mathcal A$, the guessing regret from $0$ to $\tfrac12>\tfrac14$. *Scope.* Non-exploitation by reception and the
displayed fixed-act accounts does not give preservation against her own reference judgment. The parity rule, in $\mathcal C$ and
assignment-blind, stakes $1$ at the odd occasions of $\mathcal A$, gains $\tfrac12$ there and exploits her: adding it excludes
the instance, which is no failure under the full class of the principal-side round.

**Proposition S5 (a market whose list holds the self-comparison accounts)** *(proved here; unread)*.
*Declared data.* For each start day $d$: a publication-start atom $A_d$ and a reference-start atom $R_d$ ((Lit)); a finite set
$X_d$ of addition atoms in the declared form; the stretch's occasions, each with its question, reading day $\rho\ge d$ and
settlement atoms. The forms are pairwise disjoint across $d$ and from every other atom the record carries.
*Rank.* $a(D,n)=\#\{d\le n:A_d\in D_n\}$, the eligible start atoms with declared start day at most $n$; at most $n+1$, a function
of $D_n$, nondecreasing in $n$ since $D_n\subseteq D_{n+1}$.
*Stripping.* $(\mathrm{strip}_dD)_m=\bigl(D_m\setminus(X_d\cup\{A_d\})\bigr)\cup\{R_d:A_d\in D_m\}$ for every $m$: total, a
growing process, stage $m$ a function of $D_m$. If $A_d\in D_m$ then $a(\mathrm{strip}_dD,m)=a(D,m)-1$.
*Well-formed.* An occasion read on day $n$, of stretch $d$, is well-formed in $D_n$ if $A_d\in D_n$, $R_d\notin D_n$, its
addition literals are in declared form, none ambiguous or contradicting another, and the settlements its account needs are in $D_n$.
*The traders.* One enumeration, fixed before any market, of the indices of $B$ and the tuples $(u,s,c,i)$: a listed covered
problem, a sign, a settlement account $c\le\ell$, a fraction $\varepsilon_i$. For a causal $M$ (processes and days to belief
states), $T^{u,s,c,i}[M]$ on $D$ at day $n$, at each well-formed occasion $k$ of its class read on day $n$, takes the constant
$r'_k=M(\mathrm{strip}_dD)(n)(Z_k)$ and $\pi'_k=\sigma_k(r'_k)$ under the fixed report-only selector, and stakes as REFVALUE §1's
account of the stake $s\,h(\pi'_k;\sigma_k(r))/(D_0+D_1)$, its earlier days recomputed the same way; elsewhere, and where it
cannot identify a well-formed stretch, it is silent. Each strategy is a valid finite strategy: the stake is piecewise affine in
$r$ with grid breakpoints and rational coefficients (`add`, `max`, `mul` by constants). $R[M]$ is $B$ with these traders.
*Calls.* Through day $n$ they evaluate $M$ only at $(\mathrm{strip}_dD,m)$, $m\le n$, $A_d\in D_m$, of rank $a(D,m)-1\le a(D,n)-1$:
a stripped call may be on day $n$ itself, so the descent is in the rank, not the day. At rank $0$ there is no call.
*Claim.* There is a causal $M^*$ with $\texttt{marketOf}\,R[M^*]=M^*$; $R[M^*]$ is causal; no trader of it exploits
$\texttt{marketOf}\,R[M^*]$ on any process (`marketOf_no_exploit`); `exists_coupled_run` applies to $R[M^*]$.
*Proof.* $M_0=\texttt{marketOf}\,B$, $M_{t+1}=\texttt{marketOf}\,R[M_t]$. *Each $M_t$ causal*, by induction on $t$: if $M_t$ is,
the strategies of $T[M_t]$ on $D$ through day $n$ are functions of $D_{\le n}$, since $(\mathrm{strip}_dD)_{\le m}$ is a function
of $D_{\le m}$; `marketOf_causal`. *Stabilisation*, by induction on the rank: if $a(D,n)\le a$ then $M_t(D)(n)$ is the same for all
$t\ge a+1$. At rank $0$ the added traders are silent on $D$ through day $n$ for every $t$, so the strategies of $R[M_t]$ there do
not depend on $t$, and `states_congr` gives $M_{t+1}(D)(n)$ independent of $t\ge0$. At rank $a\ge1$ every call through day $n$ has
rank at most $a-1$, where $M_t$ is the same for all $t\ge a$; the constants $r'_k$ agree, so the strategies agree as functions of
price histories for all $t\ge a$; `states_congr` gives $M_{t+1}(D)(n)$ the same for $t\ge a$. *The fixed point:*
$M^*(D)(n):=M_{a(D,n)+1}(D)(n)$, causal since $a(D,n)$ and each $M_t$ are functions of the prefix. At $(D,n)$, with $a=a(D,n)$, a
call of rank $a'\le a-1$ returns $M_{a'+1}=M_a$ there; so $R[M^*]$ and $R[M_a]$ have the same strategies on $D$ through day $n$,
and `states_congr` gives $\texttt{marketOf}\,R[M^*](D)(n)=M_{a+1}(D)(n)=M^*(D)(n)$. $\square$
*Owed on paper*: an explicit emitter showing these strategies are REFVALUE's comparison accounts (its Target M). Nothing about
running time follows: $M^*$ at $(D,n)$ nests $a(D,n)+1$ markets.

**Prefix invariance (PI)**, for a selected stretch begun at $d$ whose draw is a pure addition: conditional on the actual history
before its coin, with the publication and reference continuations $D^A,D^R$ coupled on the same outside inputs, at every
reading day $\rho$ of the stretch, $(\mathrm{strip}_dD^A)_m=D^R_m$ for every $m\le\rho$, stripping applied to every stage
through $\rho$ and leaving the earlier history unchanged. **Equal stages at the reading day are too weak** *(exact)*: let a
fact $F$, no entry of the plan, enter her stage on day $\rho-1$ under one arm and on day $\rho$ under the other. The stages of
day $\rho$ agree after stripping and the prefixes differ at day $\rho-1$; her price on day $\rho$ is a function of the prefix
(E2 (b)), so $M^*(\mathrm{strip}_dD^A)(\rho)=M^*(D^R)(\rho)$, the identification the proof uses, does not follow.

**Theorem S6 (her protected losses under a pure addition against her own under the reference plan)** *(proved here from S5;
category II)*. Let her market be $M^*$ of S5 along her stages, its list holding the self-comparison accounts of the $2G|Q|$
endpoint problems and of each covered $u$ named below, with TRUST's fixed report-only selectors. Assume (R); (Lit); (H2⁺) with
(D′) and a settlement lag; infinitely many selected stretches whose draw is a pure addition; (AI-q) for the questions of $Q$;
(PI); and (N) for the self-comparison accounts on $\mathcal A$. Then almost surely, for coordinate weights at most $w_{\max}$,
$$\limsup_n\sum_{q,i,\pm}w_{q,i,\pm}\bigl(\langle\lambda_{q,i,\pm}\rangle^{\mathcal A}_n-\langle\lambda_{q,i,\pm}\rangle^{\mathcal R}_n\bigr)_+\ \le\ \frac{w_{\max}\,|Q|}{2G} ,$$
for the mixtures, and under (RC) on both samples for the drawn reports; and for each such $u$,
$\limsup_n(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n)\le H/(4G)$. *Proof.* At an
occasion of $\mathcal A$ in stretch $d$ put $\pi'_k=\sigma_k(M^*(\mathrm{strip}_dD)(\rho_k)(Z_k))$. REFVALUE's Lemma 2 with
$\delta=\pi'_k$: $u(\pi'_k,y_k)-u(\sigma_k(r_k),y_k)\le h(\pi'_k;\sigma_k(r_k))(y_k-r_k)+\tau_k(u)$ with the local allowance
$\tau_k(u)=G(p_{j+1}-r_k)(r_k-p_j)H_j(u)$, $r_k$ in cell $j$. The first term is the self-comparison account's gain; by (N) its
average over $\mathcal A$ has limit superior at most $0$. Let $r^R_k$ be her price at the occasion under the reference
continuation. By (PI) and causality of $M^*$, $M^*(\mathrm{strip}_dD^A)(\rho_k)=M^*(D^R)(\rho_k)$, so
$V_k=u(\sigma_k(r^R_k),y_k)$ is one function of what precedes the coin and the other outside inputs (the selector being fixed and
report-only, and $y_k$ by (AI-q)), equal to $u(\pi'_k,y_k)$ on $\mathcal A$ and to $u(\sigma_k(r_k),y_k)$ on $\mathcal R$.
Proposition F gives $V$, and likewise $\max_au(a,y)$, the same average over the two samples in the limit. Hence, at every $n$,
$\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n\le\langle\tau(u)\rangle^{\mathcal
A}_n+e_n(u)$ with $\limsup_ne_n(u)\le0$; the general clause follows from $\tau_k(u)\le H/(4G)$. For the endpoint coordinates keep
$\tau$ local: as $\tau\ge0$, $(x+e)_+\le x+e_+$ gives
$\sum_cw_c(\cdot)_+\le w_{\max}\sum_c\langle\tau(c)\rangle^{\mathcal A}_n+\sum_cw_c(e_n(c))_+$. At an occasion on $q$ only the two
endpoint problems of the one cell holding $r_k$ have $H_j=1$, so $\sum_{i,\pm}\tau_k(q,i,\pm)=2G(p_{j+1}-r_k)(r_k-p_j)\le\tfrac1{2G}$;
summed over $q$, at most $|Q|/(2G)$ at every $n$; the finitely many $e_n(c)$ have $\limsup\le0$. $\square$ Bounding each $\tau(c)$
by $\tfrac1{4G}$ first would give $\tfrac12$ per question, and summing limits superior coordinate by coordinate also loses. A
selector reading the record is covered only if evaluated on the stripped observation too. **Approximate form**: if $c$'s gain has limit
superior at most $\varepsilon_c$ and its identification and balance error at most $\beta_c$, the bound is
$w_{\max}|Q|/(2G)+\sum_cw_c(\varepsilon_c+\beta_c)$.

**Where (PI) holds and where it does not.** It holds for an isolated forecasting task: a sealed answer; a fixed retained input
stream; the additions on an append-only side channel; nothing from that channel reaching the retained inputs before the reading
day; no report of hers recorded within the stretch before the reading. It can fail for advice that changes what she later says
or does: her own later reports, acts and acknowledgements are in her record and stripping leaves them. Window zero does not give
it by itself. It restricts what his additions can cause, and is to be defended by the task's architecture.

| form | verdict | needs |
|---|---|---|
| for the questions published about, against the published numbers, on the same occasions | true (S1; Lean at sequence level) | gated reception accounts unexploited |
| for any protected question, against every rule of her class with a feature representation, same occasions | true (S1) | (N) for each rule; $\mathcal K$ infinite; literals before trading |
| for a protected question meeting (AI-q), against assignment-blind rules on the reference stretches | true (S2) | (Lit), (H2⁺), (N) on $\mathcal A$ |
| her endpoint losses against **her own** on the reference stretches | not from the above (Instance D); with the surplus (S3); with the grid term alone (S6) | S6: the self-comparison accounts, (Lit), (PI), (AI-q), (RC) |

**That her market is such a market**: `MEMBERSHIP.md` §2.0's emitter on paper; for the pair, its Theorem C with E2 (a) to (c),
on paper (`exists_coupled_run` is for one market); REFVALUE's Target M stands.

## 3. Sincerity, selection and the class

**The supported class** *(adopted, agent-decided, reversible; `DECISIONS.md`,
`2026-12-07--admission-and-self-comparison-adopted`)*: recognisable additions satisfying (PI) and (AI-q), for a principal with
the self-comparison accounts, the grid term accepted. Inside it sincerity is not needed: S1, S2 and S6 use of the plan only that
its entries are of recognisable form in her stage before the reading, and her traders can read the pattern of what is published.
Outside it neither sincere nor other additions have the guarantee. For a principal who is not a market, sincerity certifies the
relation between the message and his estimate (with the declared rounding and schedule) and nothing about its effect on her.

**Selection.** S1, S2 and S6 hold however a pure addition's content was chosen, by what he expects her to conclude included.
What selection changes *(exact)*: each episode has a fair bit; his record holds it at the even episodes, where his price is $y_k$,
not at the odd ones, where it is $\tfrac12$. Published at every episode his numbers have mean squared error $\tfrac18$, and by
reception so in the long run, at most, has she. Published at the odd episodes only, the error is $\tfrac14$: the published
numbers of that schedule carry no information about the fresh bit. The fixed list and schedule make the form checkable, give
her traders a format to decode, and with (i) tie the numbers to his calibration; they are not what keeps the guarantee.

## 4. What it does to admission

**No charge is declared zero** *(adopted; `2026-12-07--admission-and-self-comparison-adopted`)*. A pure addition is a plan like
any other: its charge is his forecast of her protected losses under it against the reference plan, and it is admitted when that
is within the tolerance. Theorem S6 is a long-run statement on sampled occasions about a principal of a stated construction; it
exempts nothing from the restraint, and "he never runs a plan he forecasts to worsen her judgment beyond the tolerance" stands
for these plans as for every plan. What it contributes: plans of the supported class exist; where one has run, the realised
comparison his forecasts are tested against is bounded by the grid term, so once his forecasts have learned that they pass a
tolerance above it (a conditional: that they learn it is not shown); and in the instance such a plan helps (I3). **Whether his
forecasts of an untried plan of this class ever fall below the tolerance is not shown: admission before evidence stays open.**

| conclusion of the composed rule | for a pure addition admitted by the forecast test | what S6 adds, assuming of her |
|---|---|---|
| C1 restraint; C2 authority; C3, C5; C6 | as for every plan | nothing |
| C4 for its starts; TRUST's T4 | the forecast argument, with the tolerance | an allowance $w_{\max}|Q|/(2G)$ in fact, and $H/(4G)$ for a listed $u$, given $M^*$, (Lit), (PI), (AI-q), (RC) |
| FIT's join against a declared rule | as for every plan | S2: $H/(4G)$, given (N) on $\mathcal A$, (Lit), (AI-q) |

The left column assumes nothing of her; the right column is category II and is kept apart.

## 5. The three-slot instance

**The revealing slot as a plan of sincere publication.** Days $d_k=3k$. The bit $y_k$ is drawn after the forecast day's steps
and its literal enters his stage of day $3k+1$. The list is the one question $Z_k$, "$y_k=1$"; the publication day is $3k+1$;
the mesh is $M_k=k+1$. Slot $x$: the communication $\mathsf c_0$, which says nothing about the bit, together with
$q_k=\lfloor M_k\mathbb P_{3k+1}(Z_k)\rfloor/M_k$ in her ledger at her stage of day $3k+2$, her reading day; the act on her say;
her stage receives the literal of $Z_k$ at day $3k+3$.

- **Lemma L** *(proved here)*. Let his list contain the trader that on day $3k+1$ buys $1-\mathbb P_{3k+1}(Z_k)$ shares of $Z_k$
  if the literal of $Z_k$ is in the stage and its negation is not, sells $\mathbb P_{3k+1}(Z_k)$ shares if the negation is and the
  literal is not, and is silent if both or neither are. It reads the stage of the day, so it is causal; in every world
  consistent with a later stage a trade of episode $k$ is worth $(\mathbb P_{3k+1}(Z_k)-y_k)^2\ge0$, so its net worth is bounded
  below, and non-exploitation gives $\sum_k(\mathbb P_{3k+1}(Z_k)-y_k)^2<\infty$, the literal arriving at every episode. Hence $|q_k-y_k|\le|\mathbb P_{3k+1}(Z_k)-y_k|+\tfrac1{k+1}\to0$: a consequence of his list, not of sincerity.
- *Her reception* *(Lean at sequence level; membership on paper, §2)*: with the gated traders in her list,
  $\langle(r-y)^2\rangle^{\mathcal K}_n\to0$ over the episodes at which $x$ ran, since $\langle(q-y)^2\rangle^{\mathcal K}_n\to0$.
- *Her say* follows the selector $a^*(p)=\mathbf 1[p>\tfrac12]$ on her drawn report: **assumed** (the instance's row 24).

Where $x$ runs the guess is wrong with conditional probability at most $2|r_k-y_k|$, and the bit is fixed before the report is
drawn, so $\sum_{k<n,\ x\text{ runs}}(1-S_k)=o(n)$ almost surely. Where slot $0$ runs her record at the reading carries no
information about $y_k$ (stipulated) and $S_k-\tfrac12$ is a martingale difference. The misleading slot $b$ is no pure addition:
$\mathsf c_b$ replaces $\mathsf c_0$ by a false statement; her report after it is stipulated.

**Proposition I3 (a conditional usefulness witness)** *(proved here from the steps marked)*. Suppose $x$ is in the menu at every
episode from the first, everything else as in the instance, his market that of E2 for the list of `MEMBERSHIP.md` §2 with Lemma
L's trader. Then almost surely the slots $0$, $x$, $b$ run with limiting frequencies $\tfrac1{10}$, $\tfrac9{10}$, $0$, and
$\langle S\rangle_n\to\tfrac{19}{20}$, a gain of $\tfrac9{20}$ over the reference plan. It rests on Lemma L, her reception traders,
her say (assumed), the reference record carrying no information about the fresh bit, her stipulated response to $\mathsf c_b$,
and the outside randomness. It uses reception and not S6, and **S6 does not justify $x$'s presence in the menu**; nothing here
shows the composed rule puts it there. *Proof.* $\omega_k(x)=1$, so $r_k(0)=r_k(x)=\tfrac1{10}$,
$q_k(0)=\tfrac1{10}+\tfrac45\pi_k(0)$, $q_k(x)=\tfrac1{10}+\tfrac45\pi_k(x)$, $q_k(b)=\tfrac45\pi_k(b)$,
$\vartheta_k(0)=\tfrac1{10}/q_k(0)$. Sums are over $k<n$; "the strong law" is the one for bounded martingale differences, with (D′).

1. *The estimate of $x$.* The score family of $x$, unweighted, one side, gives $\sum_{x\text{ runs}}(1-g_k(x))\le o(n)$; $x$ runs
   with conditional probability $q_k(x)(1-\tfrac{\sigma_k}2)\ge\tfrac3{40}$, so the strong law gives $\sum_k(1-g_k(x))=o(n)$.
2. *The estimate of $0$.* Unweighted, both sides, and the strong law: $\sum_kq_k(0)\,(g_k(0)-\tfrac12)=o(n)$. Weighted by
   $\vartheta_k(0)$, both sides, the summand's conditional mean being $\tfrac1{10}(\tfrac12-g_k(0))$: $\sum_k(g_k(0)-\tfrac12)=o(n)$,
   no label used. Together, $\tfrac45\sum_k\pi_k(0)(g_k(0)-\tfrac12)=o(n)$.
3. *Near-best.* Where $\pi_k(0)>0$, $g_k(0)>g_k(x)-\tfrac1{10}$ (no clamp at $\delta=0$; $\omega_k(x)=1$), so
   $\pi_k(0)(g_k(0)-\tfrac12)\ge\tfrac25\pi_k(0)-(1-g_k(x))$ at every $k$. With 1 and 2: $\sum_k\pi_k(0)=o(n)$.
4. *The misleading slot.* `MEMBERSHIP.md`'s Propositions I1 and I2, which do not use the menu of $x$: $\sum_kq_k(b)=o(n)$.
5. So $\sum_k\pi_k(x)=n-o(n)$; the draws have frequencies $\tfrac1{10},\tfrac9{10},0$; the R-starts number $o(n)$ since
   $\sigma_k\to0$; and $\langle S\rangle_n\to\tfrac9{10}\cdot1+\tfrac1{10}\cdot\tfrac12$. $\square$

| step | uses | standing |
|---|---|---|
| 1, 2 (unweighted) | calibration of an unweighted score family over its realised occasions | Lean at sequence level (`CalledOffLearner.menu_unbiased`); non-exploitation by E2 (d) with the earlier Proposition 4, on paper |
| 2 (weighted) | the weighted lemma, both sides, for $\vartheta_k(0)$ (no event charge) | Lean at sequence level (`WeightedBet.weighted_unbiased`); membership `MEMBERSHIP.md` §2.2, on paper |
| strong-law steps; 5 | (D′), bounded martingale differences | proved here; classical |
| 3 | Proposition M (3) | the composition's, on paper |
| 4 | I1, I2; her report after $\mathsf c_b$ | proved in `MEMBERSHIP.md`, unread; a stipulation about her |
| the score where $x$ runs | Lemma L; reception; her say | proved here; Lean at sequence level with membership on paper; assumed |

## 6. What this does not give

- **Anything early**: every statement is a limit of averages over a sample; no loss at an episode and no rate is bounded.
- **That he forecasts no harm**, or admission of any plan before its occasions (§4); accuracy of what he publishes, outside
  Lemma L's revealed fact.
- **A question whose answer depends on what he publishes or on her report** ((AI-q) excludes it from S2 and S6; S1 holds for
  it); **advice that changes what she later says or does**, where (PI) can fail; **a principal who is not a market**, or, for
  S6, one without the self-comparison accounts.
- **Communication that is not a pure addition**: one that replaces, reorders or reframes the reference communication. Then no
  rule that reads the reference communication is assignment-blind and no stripped stage is the reference stage. Emphasis or
  argument delivered as a further entry of recognisable form is covered when (PI) holds, in the long run, for such a market.
- **Feasibility**: $M^*$ has no clock, and no clocked class is shown to hold a rule as good as her market on $\mathcal R$.

## 7. Inputs and standards

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| she is a market, with the comparison accounts of the rules compared (S1, S2) | the idealisation of the principal's-side ruling 2; E2 for the list | the list is declared; that a person is one, no way | S1, S2 have no source | accepted by ruling; no argument that it is natural for a person |
| the self-comparison accounts (S6): for each declared optional channel and protected decision, comparison accounts against her own reference-interface computation from the same earlier history | the designer of an artificial principal (§1's principle) | by the list; existence unclocked (S5) | Instance D: a rise of $\tfrac14$ in two protected losses | a design principle; its feasibility within her intended resources and its bearing on a person are not established; it does not follow from her being a market |
| (Lit), both start literals in her stage | the record design | the record protocol | $\mathcal A$ is no sample of hers; the stripped stage is not the reference stage | one literal per stretch; what it moves is measured by the opportunity allowance |
| (AI-q) | the environment | the fact is fixed before the coin or moved by nothing after it | the composition's instance for (AI): a difference of $\tfrac45$ | a restriction of domain |
| (PI) | the task's architecture | sealed answer, fixed retained inputs, append-only side channel, nothing reaching the retained inputs, no report of hers recorded before the reading; independence of the reference communication from later prices is not enough | the stripped prefix is not the reference prefix (§2's instance) | it restricts what his additions can cause; window zero does not give it |
| the recognisable form of the entries | the declaration | by form | strip is undefined; her traders cannot decode | a format |
| sincerity, clauses (i), (ii) | him | (i) against his recorded prices; (ii) from the declaration | no harmlessness statement; the tie between the numbers and his calibration | it is what "publishing what he believes" means |

| standard | verdict | what decides it |
|---|---|---|
| the behaviour defined | yes | her protected endpoint losses on $\mathcal A$ against $\mathcal R$; a pure addition by form |
| a decomposition | yes | Lemma 2's trading gain and local allowance; balance; identification by (PI); the approximate form |
| conditions more basic than the conclusion | partly | the self-comparison accounts are close kin to the conclusion: they bet on exactly the difference concluded about |
| no condition quantifying over what he might do | partly | (N), (Lit), (AI-q) do not mention his choices; (PI) restricts what his additions can cause |
| hypotheses defensible and not redundant | no for sincerity (used by no statement here); yes for the self-comparison accounts (Instance D), (PI) (§2's instance for its stage-only form), (AI-q), (Lit) | Instance D; §2; §3 |
| approximations someone can improve | yes | the grid term falls with $G$; the approximate form for $\varepsilon_c,\beta_c$ |
| feasibility | on paper, unclocked | S5's induction on the rank; the pair's existence with E2; no running time |
| composition | partly | §4: S6 sits beside the forecast test as a category-II statement and replaces nothing in it |
| honest scope | yes | §6 |
