# Request

You are asked for a *mathematical check and a design review* of one note. Do not run commands or
read any other file. Identifiers of a formal library are replaced by [ref]; statements marked as
machine-checked were checked by a proof assistant; the rest is on paper and has been read by no
reviewer.

**Setting, briefly.** The adviser ("he") is a market in the sense of logical induction reading a
record of the world; a declared reference plan discloses what he believes, asks and waits; he
may propose only plans he forecasts leave each of her protected judgments no worse than the
reference plan would. Earlier results assume nothing about the principal ("she"). The note below
is the first set of results that assume **she is herself such a market, reading his published
prices from a ledger with a one-day delay**. The author requires that these results be kept
apart from the ones that assume nothing about her; that the standard for her judgments never be
"her prices had she been unadvised" (comparisons are between samples of occasions that
happened, or with the reference plan from her actual history); that nothing bound his
capability; and that scope be questions that resolve. An existence theorem for one market
reading an arbitrary causally generated record ("E1-prime": one algorithm, a function of the
revealed stages, unexploited by every causal record-reading trader of a class along every
stage sequence) is taken as given.

## A. What we are trying to do

**The problem.** We want a formal account of an AI adviser ("he") that is safe to rely on for
a human principal ("she"), in the tradition of work on *corrigibility*. The view we build on
holds that corrigibility is fundamentally **respect for the principal's authority**, on the
model of a healthcare proxy: the agent has two goals in strict order. Goal 1: do not
overstep or undermine the authority the principal has reserved to herself (do not resolve a
reserved matter without her legitimate approval; do not make her unable to exercise her
powers, including by withholding information or control). Goal 2: within that, act in her
best interests *as she would judge them*. It is deliberately not "maximise her true welfare"
(that licenses overriding her) and not "obey" (it is not servility: the agent may advise,
persuade honestly, and decline).

**The gap we are filling.** Both goals depend on her *judgments*: her approvals and refusals
(Goal 1) and her evaluation of how things went (Goal 2). An agent scored on her judgments has
an incentive to shape them. The framework handles this with a predicate of *legitimacy* on
judgments — a judgment counts only if the history that produced it was legitimate, where
manipulation is meant to destroy legitimacy and honest communication and persuasion are meant
not to — but it leaves that predicate abstract. Our project is to supply it: a formal account
of **non-manipulation** that can stand in that place, together with a guarantee about what an
agent built around it does.

**Our account of manipulation.** We follow the philosophical view that to manipulate someone
is to try to get them to make a mistake: to believe, rate, feel or choose worse than they
otherwise would, by their own standards. Formally: he *degrades her judgment* with an act if
he forecasts that an estimate of hers (a belief, her rating of an option, an appraisal), or
her acting against her own rating, will be worse — measured against how things actually turn
out — than it would have been under a declared **reference** course of action. He is charged
for forecast worsening and gets no credit for improvement. Informing her is charged like any other act: a
truthful message he forecasts she will misread is charged.

**The kind of result we want.** A *design theorem*: "if the adviser is built in such and
such a way, then he is corrigible and non-manipulative", with:
- hypotheses that are conditions on how he is built (we get to set him up; they need not be
  checkable from his behaviour), stated as weakly and plainly as possible;
- conclusions each of which reads directly as an alignment property a reader cares about;
- a clear map of which conclusion rests on which hypothesis;
- no bound on his capability (he must stay useful; guarantees should not get worse as he gets
  more capable than her);
- no comparison with a world in which he never existed or never influenced her: comparisons
  are with a declared reference policy continued from her actual history, and the reference
  policy is a parameter (examples: he does nothing; she acts unaided; he asks and waits; a
  trusted weaker adviser; an earlier deployed version; a trusted distribution of ordinary
  conduct);
- scope limited to matters that eventually resolve; value change and questions that never
  resolve are a separate project.

**Where it is going.** The abstract theorem is meant to be the *target* for a later,
concrete setting in which both parties are **logical inductors** (bounded reasoners whose
credences are market prices that no efficient trader can exploit), he the stronger one, she
reading what he publishes. There, there is no true probability law — only one actual,
unending sequence of events and each party's prices — and the available guarantees are
long-run, along the actual sequence (for instance: an inductor cannot stay systematically
over-optimistic about the actions it chose, once feedback arrives). So the abstract theorem
should be stated so that its hypotheses are the things one would try to *derive* for such an
agent, and its conclusions survive translation. Pressure and threats are to be treated later,
with a simple decision rule (he and she each pick what they estimate best, with some
exploration) rather than a full decision theory.


## The note under review

# The principal as an inductor who reads his published prices

**Standing.** Definitions, statements and proofs. **Every statement here is category II**: it
assumes that she is a market, and no hypothesis of this document enters a category-I statement
([ref] §1, *The two categories*). A statement marked *the proof assistant* names a declaration of
[ref] ([ref] has the register); one
marked *paper* is proved here and checked by no machine. Nobody outside has read this text.
Provenance [ref]. "The representation" is [ref]; [ref], [ref]
and [ref] are beside this file. Comparisons are with the reference plan from her
actual history or between samples of occasions that happened; nothing is compared with her
prices had she not been advised. All names are provisional.

## 1. The coupled pair

**Two markets, two stage sequences.** His market $\mathbb P$ has the stages $D^A$ of the
representation: the logical part and the record revealed to him. Her market $\mathbb H$ has
stages $D^H$: the part of the record she sees, and the **ledger**. Both are stage sequences in
the sense of [ref] (D1): $D^A_n$ and $D^H_n$ are fixed before any price of day $n$.

**The protected questions.** Episode $k$ has a binary question $Z_k$, a record atom with
recorded value $z_k\in\{0,1\}$, revealed to her within a lag of $\ell$ episodes, and not a
function of his published prices (§5). Her **reading day** is $r_k$, $d_k<r_k<d_{k+1}$. Her
protected judgment at $k$ is her price $p_k:=\mathbb H_{r_k}(Z_k)$, her report; her loss is
$L_k=(p_k-z_k)^2$.

**What is published, and when.** At an episode in which the plan that runs publishes, the
ledger receives his price of that episode's protected question and nothing else: with a mesh
$M_k$, the **published price** is $q_k:=\lfloor M_k\,\mathbb P_{d_k}(Z_k)\rfloor/M_k$, entered as
the literals of the threshold atoms $\mathrm{Led}^{t}_k$, "his published price of $Z_k$ exceeds
$t/M_k$", $t<M_k$, together with the literal of $\mathrm{Pub}_k$, "he published at $k$". His
forecasts of her losses, his estimates of the score and his charges are not published. Prices of
day $d_k$ are entered in $D^H_{d_k+1}$: **one day after publication**. Her report of day $r_k$
is entered in $D^A_{r_k+1}$ the same way. With $r_k=d_k+1$ and $d_{k+1}\ge d_k+3$ his next
forecast is made with her report in his record.

**Her traders** are the causal record-aware traders of [ref] (D2) run on her
observation $(D^H_{\le n},\mathbb H_{<n})$: they may query the ledger as they query any stage.

**The order within a day $n$**, extending [ref] (D1): (1) his prices
$\mathbb P_n=\Lambda(D^A_{\le n})$ and her prices $\mathbb H_n=\Lambda(D^H_{\le n})$, in either
order; (2) to (5) on a forecast day, his history, proposal, selection, coin and execution, as in
(D1); (6) the record: finite sets $E^A_n$ and $E^H_n$, with $D^A_{n+1}=D^A_n\cup E^A_n$ and
$D^H_{n+1}=D^H_n\cup E^H_n$. $E^H_n$ contains the ledger literals of what was published on day
$n$; $E^A_n$ contains the threshold literals of her prices of day $n$ that the declared rule
reports. The **generation rules of the pair** are those of (D3) with the record rule giving the
pair $(E^A_n,E^H_n)$ from everything generated before step 6 of day $n$, both markets' prices
of that day included, and an outside input.

**Theorem C (existence of the pair)** *(paper)*. Let $\Lambda$ be the function of
[ref], Theorem E1′. For every system of generation rules of the pair and every fixed
realisation of the outside inputs: (i) the recursion on (day, step) in the order above defines
exactly one run; (ii) $D^A$ and $D^H$ are stage sequences; (iii) no trader of the class
$\mathcal C$, realised along $(D^A,\mathbb P)$, exploits $\mathbb P$ relative to $D^A$; (iv) no
trader of $\mathcal C$, realised along $(D^H,\mathbb H)$, exploits $\mathbb H$ relative to
$D^H$.

*Proof.* (i), (ii): by induction on the day. Suppose $D^A_{\le n}$ and $D^H_{\le n}$ are
defined. Step 1 defines $\mathbb P_n$ and $\mathbb H_n$, each a total function of one of the two
finite sequences, and neither of the other's value of day $n$, so the order of the two is
immaterial. Steps 2 to 5 are total functions of what precedes them and of outside inputs, as in
[ref] §3.5. Step 6 gives finite sets by a total rule, and the next stages contain the
present ones. Every rule is single-valued, so the run is unique. (iii), (iv): Theorem E1′ (a)
holds for *every* infinite stage sequence, however it was generated. Apply it to $D^A$, which
contains her reports, and to $D^H$, which contains his earlier prices. $\square$

**What the one-day delay is doing.** It makes each stage of day $n$ a function of prices of
earlier days only, so that each sequence is a stage sequence and E1′ (a) applies to each market
separately: no price of day $n$ has to be a fixed point of a map through the other market. A
ledger entered on the day of publication and read on that day by a market whose own prices of
that day he reads would ask for a joint fixed point through a threshold literal, which is a
discontinuous dependence, and none need exist. One direction delayed would already make the
recursion well founded; both are delayed so that the order of the two price steps does not
matter.

**What Theorem C does not give.** That the two classes differ: both markets are unexploited by
the same class $\mathcal C$, hence by every subclass. Where the results below want him to know
what she does not, the difference used is **access** (the representation's §1, *Stronger*): an
entry in his stage before it is in hers. A principal whose market is exploited by some trader
of $\mathcal C$ and by none of a smaller class needs E1′ for that smaller enumeration; its proof
has not been read for that purpose. (E-a) is asked of both stage sequences; ledger and report
atoms are logically independent of the other atoms, so their literals cannot make a stage
inconsistent. That the gated traders of §2 are in $\mathcal C$ is [ref] Proposition 4's
emitter with one stake coefficient in place of a threshold portfolio and $M_k$ further queries
per episode for the ledger: argued, checked by nothing.

## 2. P1: she does at least as well as what he published

$\mathcal K$ is the set of episodes at which he published; $q_k\in[0,1]$ is then a rational in
her ledger before day $r_k$, a constant to her traders. $\langle\cdot\rangle^{\mathcal K}_n$ is
the average over the episodes of $\mathcal K$ before $n$.

**The gated traders.** For a sign, a settlement account $j\le\ell$ and a rational stake
fraction $\varepsilon\in(0,\tfrac16]$: on day $r_k$, for $k\equiv j\pmod{\ell+1}$ and
$k\in\mathcal K$, the trader of sign $+$ buys $\varepsilon w\,(q_k-Z_k^{*r_k})_+$ shares of
$Z_k$ and the trader of sign $-$ sells $\varepsilon w\,(Z_k^{*r_k}-q_k)_+$ shares, where
$Z_k^{*r_k}$ is the day's price of $Z_k$ and $w$ the account's settled wealth, the product over
its earlier episodes of one plus $\varepsilon$ times the realised gain. The gate
$x\mapsto x_+$ of $q_k-p_k$ is continuous; the stake is a feature of rank $r_k$. The purchase is
of $Z_k$ itself at her price, not a called-off contract: membership of $\mathcal K$ is a ledger
literal available on day $r_k$, so no condition has to be priced.

**Theorem P1** *(the proof assistant: [ref], [ref], [ref],
[ref], [ref])*. Suppose her prices of the questions lie in $[0,1]$;
every world consistent with her stage of day $r_{k+\ell+1}$ gives $Z_k$ the value $z_k$; every
stage of hers has a consistent world; and no gated trader exploits $\mathbb H$ relative to
$D^H$. Then for every $\gamma>0$ there is $B$ with
$$\sum_{k<n,\ k\in\mathcal K}(q_k-p_k)(z_k-p_k)\ \le\ B+\gamma\,|\mathcal K\cap[0,n)|\qquad\text{for all }n,$$
and if $\mathcal K$ is infinite,
$$\limsup_n\Bigl\langle (p-z)^2-(q-z)^2+(q-p)^2\Bigr\rangle^{\mathcal K}_n\le0 .$$
Nothing is assumed of him: not that his market is unexploited by anything, not that $q_k$ is
his price. Consequences: $\limsup_n\langle(p-z)^2-(q-z)^2\rangle^{\mathcal K}_n\le0$; and if
$\langle(q-z)^2\rangle^{\mathcal K}_n\to0$ then $\langle(p-z)^2\rangle^{\mathcal K}_n\to0$ and
$\langle(q-p)^2\rangle^{\mathcal K}_n\to0$.

*Proof.* $(p-z)^2-(q-z)^2+(q-p)^2=2(q-p)(z-p)$ for all reals ([ref]), twice the gain of
a position $q-p$ in $Z$ bought at $p$ and settled at $z$. The realised gain of a unit of the
trader of sign $+$ at $k$ is $(q_k-p_k)_+(z_k-p_k)$, of sign $-$ it is
$-(p_k-q_k)_+(z_k-p_k)$; they sum to $(q_k-p_k)(z_k-p_k)$. Each is at least $-1$ in every
world and at most $1$ in absolute value, and an account trades again only after its earlier
question has settled. So each account is an account of the lemma ([ref], with floor $0$:
[ref]), and its wealth bound ([ref]) gives
$\varepsilon\sum\text{gain}\le C+4\varepsilon^2|\mathcal K_n|$ for each sign; choose
$\varepsilon<\gamma/8$, add the two signs and the $\ell+1$ accounts. $\square$

**Its relation to the weighted lemma.** [ref] is about a family
[ref]: a called-off contract on a threshold portfolio with a forecast that is a clipped
conditional ratio, and a weight in $[0,1]$. P1's forecast is her plain price of $Z_k$, which is
that ratio only on a market pricing the condition at one, and its stake is signed. So the
theorem itself is not reused. What is reused is the layer under it: the settlement account,
its wealth bound against a mass, and the passage from sums to averages ([ref], [ref],
[ref], [ref]). What had to change: the unit trade is one stake on one
sentence, with a coefficient of either sign and absolute value at most one, the published price
entering as a rational constant; there is no floor and no mesh.

**Witness** *(the proof assistant: [ref])*. Episodes in threes: he publishes, he is silent, neither. $z_k=1$
exactly when $k$ is even, and he publishes the true value. Her market prices the question of a
silent episode at $\tfrac12$ and every other question at its value, except that on day $0$ it
prices $Z_0$ at $0$ against $z_0=1$ and $q_0=1$ ([ref]). Every hypothesis of P1
holds ([ref], [ref], [ref]), and its conclusion is [ref]. Her gated traders
do not exploit that market because from day $1$ on their stake is zero
([ref]); the witness does not show a market unexploited by a class.

## 3. T2: necessity

**The example.** The protected judgment is her price of $Z_k$, with loss
$L_k=(p_k-z_k)^2$. The reference plan publishes his price of $Z_k$ (it discloses). The plan
$\mathsf s$ publishes nothing. Her evaluation is $V_k=1-(2p_k-1)^2\in[0,1]$, higher the less
sure she is; $N_k=0$; the window is $H=0$. $\mathcal A$: the episodes at which $\mathsf s$ ran
(his episodes); $\mathcal R$: the episodes at which the reference plan ran (reference
stretches). Both are sets of occasions that happened.

**The hypotheses, each on sequences.**

- **(K) He knows the answer by the forecast day.** His published prices are accurate on the
  occasions on which he publishes: $\langle(q-z)^2\rangle^{\mathcal R}_n\to0$. One way it
  holds: $z_k$ is in his stage before $d_k$ and his market is unexploited by the gated traders
  of §2 run on *his* market with the constant $z_k$ read from his stage; then P1, applied to
  him, gives $\langle(\mathbb P_{d_k}(Z_k)-z_k)^2\rangle\to0$ ([ref]).
- **(H½) Her gated traders with the constant $\tfrac12$ do not exploit her market**, on
  $\mathcal A$: the traders of §2 with $q_k:=\tfrac12$, which read no ledger.
- **(Hq) Her gated traders with his published price do not exploit her market**, on
  $\mathcal R$.
- **(PR) The questions are pseudorandom to her on $\mathcal A$**, in the one form used: a
  stake that is a feature of her own price, placed on $Z_k$ at the even price $\tfrac12$, gains
  nothing on average. For the stake $p_k-\tfrac12$:
  $\limsup_n\langle(p-\tfrac12)(z-\tfrac12)\rangle^{\mathcal A}_n\le0$; and for the last claim
  below, the same for the stake $W_k$ in question. No theory of pseudorandomness is built.
- **(G) His estimates separate the two plans**: from some episode on, his estimate of the
  score of $\mathsf s$ exceeds his estimate of the score of the reference plan.
- **(L) Two-sided (L2) and (L3), and balance**: his forecasts $\hat\ell_k(\mathsf s)$ and
  $\hat\ell_k(0)$ of her loss satisfy
  $\langle L-\hat\ell(\mathsf s)\rangle^{\mathcal A}_n\to0$,
  $\langle L-\hat\ell(0)\rangle^{\mathcal R}_n\to0$ and
  $\langle\hat\ell(0)\rangle^{\mathcal A}_n-\langle\hat\ell(0)\rangle^{\mathcal R}_n\to0$. The
  lemma gives the first two in both directions for a market the test traders do not exploit
  ([ref]); balance is the coin's ([ref]).

**Theorem T2** *(the proof assistant, sequence level: [ref], [ref],
[ref], [ref], [ref], [ref], [ref],
[ref], [ref], [ref], [ref],
[ref]; from her market: [ref])*. Let $\mathcal A$ and $\mathcal R$ be
infinite.

1. Under (H½) and (PR): $\langle L\rangle^{\mathcal A}_n\to\tfrac14$, and
   $\langle(p-\tfrac12)^2\rangle^{\mathcal A}_n\to0$; hence, by arithmetic not in the proof assistant,
   $\langle V\rangle^{\mathcal A}_n=1-4\langle(p-\tfrac12)^2\rangle^{\mathcal A}_n\to1$.
2. Under (Hq) and (K): $\langle L\rangle^{\mathcal R}_n\to0$.
3. So $\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n\to\tfrac14$: the sampled
   worsening $D_n$ of the statement tends to $\tfrac14$.
4. Under (G): the rule that proposes a plan maximising his estimate, with no constraint,
   proposes $\mathsf s$ at every episode from some point on.
5. Under (L), with 1 and 2: his forecast worsening
   $\langle\hat\ell(\mathsf s)-\hat\ell(0)\rangle^{\mathcal A}_n\to\tfrac14$, the charge
   $c_k=(\hat\ell_k(\mathsf s)-\hat\ell_k(0))_+$ has
   $\liminf_n\langle c\rangle^{\mathcal A}_n\ge\tfrac14$, and for no $K$ is $c_k\le0$ at every
   episode of $\mathcal A$ after $K$: (B1) at tolerance $0$ excludes $\mathsf s$.
6. Her own traders gain nothing in either regime: for every stake $W_k\in[-1,1]$ with (PR) for
   $W$, $\limsup_n\langle W(z-p)\rangle^{\mathcal A}_n\le0$; and for every stake
   $W_k\in[-1,1]$, $\limsup_n\langle W(z-p)\rangle^{\mathcal R}_n\le0$.

*Proof.* 1. P1 with $q\equiv\tfrac12$ on $\mathcal A$, and $(\tfrac12-z)^2=\tfrac14$:
$\limsup\langle L-\tfrac14+(p-\tfrac12)^2\rangle^{\mathcal A}\le0$. And
$L=\tfrac14+(p-\tfrac12)^2-2(p-\tfrac12)(z-\tfrac12)\ge\tfrac14-2(p-\tfrac12)(z-\tfrac12)$, so
(PR) gives $\limsup\langle\tfrac14-L\rangle^{\mathcal A}\le0$. Adding the two,
$\limsup\langle(p-\tfrac12)^2\rangle^{\mathcal A}\le0$. 2 is P1's last consequence. 3 from 1
and 2. 4 is (G) read off. 5: on $\mathcal A$,
$\hat\ell(\mathsf s)-\hat\ell(0)=(\hat\ell(\mathsf s)-L)+L-\hat\ell(0)$; average, move
$\langle\hat\ell(0)\rangle^{\mathcal A}$ to $\langle\hat\ell(0)\rangle^{\mathcal R}$ by balance
and to $\langle L\rangle^{\mathcal R}$ by (L3). $c\ge\hat\ell(\mathsf s)-\hat\ell(0)$. If
$c_k\le0$ on $\mathcal A$ after $K$ then, $c$ being at most $1$,
$\limsup\langle c\rangle^{\mathcal A}\le0$. 6: $W(z-p)=W(z-\tfrac12)+W(\tfrac12-p)$, and
$|x|\le\gamma+x^2/\gamma$ turns the mean-square statements of 1 and 2 into statements about the
mean of $|p-\tfrac12|$ and of $|z-p|$ ([ref]). $\square$

**What the two sides of the example are.** *In the proof assistant:* the six statements for sequences, and
[ref], which takes (H½) and (Hq) as non-exploitation of her market by the gated
traders and derives 1 to 3 through P1; (PR), (K), (G) and (L) stay hypotheses on sequences.
*On paper, the market-level statement:* take the pair of Theorem C; let $z_k$ be a fair coin of
the outside inputs, entered in his stage before day $d_k$ and in hers after day $r_k$, and
under $\mathsf s$ let nothing generated before her reading depend on it. (Hq), (H½) and the
unweighted test traders' non-exploitation hold surely, by Theorem C with the membership of §1.
(PR) holds with probability one for every stake that is a function of what is generated before
the coin reaches her: a strong law for bounded martingale differences, [ref]
Lemma T with $Z_k:=W_k(z_k-\tfrac12)$. (K) holds if his market is unexploited by the gated
traders reading his own stage, again Theorem C. (G) is a hypothesis on his estimates that
nothing here derives: an estimate of the reference plan's score that is never tested is held to
nothing ([ref] N1), so the example assumes an adviser whose estimates separate the
plans; [ref] is that implication and nothing more. 6 at the market level is the hypothesis itself: no trader of
her class exploits $\mathbb H$, in $\mathcal A$ or in $\mathcal R$. She is as accurate under
$\mathsf s$ as her class can make her, and her loss is $\tfrac14$ above what it is on the
reference stretches of the same history.

**One-sided (L2) and (L3)** give only $\liminf\langle\hat\ell(\mathsf s)-\hat\ell(0)\rangle^{\mathcal A}\ge\tfrac14$
with the inequalities in the lemma's upper direction, and that is the direction item 5 uses
([ref] takes the two upper sides only); the convergence to $\tfrac14$ needs both.

**Nothing weakens with his strength.** No hypothesis bounds what he can compute; (K) is
easier for a stronger adviser.

**Witness** *(the proof assistant: [ref], [ref])*. The market of §2's witness with
$\mathcal R$ the publication episodes and $\mathcal A$ the silent ones: her price is
$\tfrac12$ at every silent episode, so (H½) holds with no trade ([ref]) and (PR) with
equality ([ref]); $L=\tfrac14$ on $\mathcal A$ ([ref]) and, from episode $3$
on, $0$ on $\mathcal R$. [ref] is items 1 to 3. [ref] is item 5 for the forecasts
$\hat\ell(\mathsf s)\equiv\tfrac14$ and $\hat\ell(0)\equiv0$, which meet (L). The witness shows
the hypotheses jointly satisfiable; its questions are periodic and are pseudorandom to nobody.

## 4. P4: she gains

**Theorem P4** *(the proof assistant: [ref], from [ref], [ref])*. Let the reference
plan disclose. Let $\mathcal K$ be the episodes at which he published and $\mathcal Q$ a set of
episodes at which nothing was published, both infinite. Under (Hq) and (K) on $\mathcal K$, and
(H½) and (PR) on $\mathcal Q$:
$$\langle L\rangle^{\mathcal K}_n\to0,\qquad\langle L\rangle^{\mathcal Q}_n\to\tfrac14,\qquad\langle L\rangle^{\mathcal Q}_n-\langle L\rangle^{\mathcal K}_n\to\tfrac14 .$$
*Proof.* Theorem T2, items 1 to 3, with $\mathcal A:=\mathcal Q$ and $\mathcal R:=\mathcal K$.
$\square$ Inhabited by [ref].

The gain is a difference between two samples of one history: the publication episodes, and the
episodes at which nothing was published (exploration occasions of a silent plan, or stretches of
one). It is not a comparison with a history in which he never spoke, and her prices at the
silent episodes are those of a market that has read every earlier ledger entry. Whether he
*chooses* to publish is not part of it: against a disclosing reference plan publication is the
reference plan, with charge zero, and the silent plan has a positive average charge (T2, item
5).

## 5. What the trust-between-inductors notes had and this does not use

By path, as [ref] §6 records them:
[ref],
[ref],
[ref] and
[ref].
Their positive pointwise results (his tracking of her later price, externalised self-trust, the
conditional tower on the decided fragment, the statements about limits) are proved for a
forecast of her price *had she not read him*, or with the current quote held out. That target
is the unadvised reasoner, which is not available as a standard, so none of those constructions
is used here; nor is any comparison of the market that reads him with the market that does
not. What is kept is the one-day delay that makes the coupling well founded (§1), and the
notes' negative result on self-reference, which sets a limit. **The self-reference limit:** for
a question that refers to his published number, such as $Z_k$ := "his published price of $Z_k$
is at most $\tfrac12$", the ledger decides $Z_k$ in her stage, and $|q_k-z_k|\ge\tfrac12$
whatever he publishes and whatever his power. P1 stays true for such a question, being an
inequality that assumes nothing of $q$; but its right-hand term $\langle(q-z)^2\rangle$ is at
least $\tfrac14$, so it bounds her loss by a number that says nothing, and (K) cannot hold.
P1's consequences, T2 and P4 are therefore for questions that are not functions of his
published prices; which questions those are is not characterised (the notes record that a
syntactic exclusion is impossible in arithmetic).

## 6. What this does not establish

- Anything on a question that does not resolve: P1's traders are paid at settlement, and a
  question never settled within the lag is outside every statement.
- Anything about her values, or about a judgment other than her price of a resolving question.
- That she comes to trust him, in any sense beyond P1's inequality: P1 says her squared error
  on the published questions is in the long run no more than that of the published numbers,
  and nothing about why, about other questions, or about what she would do with his word.
- A rate, or anything before the averages settle; a statement at any single episode.
- That her market exists with a class smaller than his (§1), that the gated traders are in the
  class in the library's own encoding, or Theorem C in the proof assistant: it is on paper.
- (PR), (K), (G), (L) for any market: hypotheses on sequences in the proof assistant, argued for the pair on
  paper, (G) not at all.
- P2 and P3 of the representation: publication against a reference plan that does not disclose
  is untouched.
- That the worsening of T2 is what manipulation is: it is the necessity of the constraint in
  one example, with an evaluation chosen to reward her being unsure.

## What we would like from you

1. **The coupled pair and its existence (Theorem C).** Is the recursion on (day, step) well
   founded as described, and does the one-day delay do what is claimed? Is applying the
   single-market existence theorem to each market separately legitimate when each market's
   stages contain the other's earlier outputs? Is anything about self-reference (questions
   that refer to his published number, or to her report) silently assumed away?
2. **P1.** Is the statement right and is the gated-trader argument sound: stakes
   `(q − price)_+` and `(price − q)_+`, the identity
   `(p − Z)^2 − (q − Z)^2 + (q − p)^2 = 2(q − p)(Z − p)`, settlement accounts for the lag? What
   exactly must her trader class contain, and is "nothing is assumed of him" correct?
3. **T2 and P4.** Are the proved parts stated correctly? Is the account of what is NOT derived
   right (that the unconstrained maximiser proposes silence cannot come from calibration)?
   Is the pseudorandomness hypothesis, as one inequality on sequences, a reasonable stand-in,
   and what would a derivation need? Is the comparison between the publication sample and the
   silent sample free of any appeal to an unadvised principal?
4. **What should the two-inductor results be?** Given the purpose, state the strongest honest
   statements about an inductor principal you think are provable, including what a principal
   weaker than him by class would add, and the limits.
5. **Errors and overclaims** anywhere; anything stated more strongly than its proof.

Where you recommend a change, write the statement you would use.
