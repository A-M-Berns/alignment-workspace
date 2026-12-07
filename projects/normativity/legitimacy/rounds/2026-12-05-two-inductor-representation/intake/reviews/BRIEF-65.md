# Request

You are asked for a *mathematical check and a design review* of two notes. Do not run commands
or read any other file. Identifiers of a formal library are replaced by [ref]; statements
marked as machine-checked were checked by a proof assistant, the rest are on paper and have been
read by no reviewer.

**Setting, briefly.** The adviser ("he") is a market in the sense of logical induction, reading a
record of the world; a declared reference plan (disclose, ask, wait) is the baseline; he may
propose only plans whose forecast effect on each of her protected judgments is no worse than
the reference plan's. A machine-checked "called-off bet" lemma makes a conditional forecast
right on average over the occasions on which its recorded condition is realised, provided a
named family of traders cannot exploit his market. Section C is the usefulness argument in its
second form: a price-weighted version of that lemma and a rule that always acts, drawing the
plan from a mixture of a uniform exploration component and a continuous near-best choice, with
the exploration label assigned after the score has settled. Section D concerns a listed
one-off catastrophic event: what can be guaranteed with no assumption that his models cover the
true law of the world, and what the weakest sufficient assumption is. The author does not want
the work to lean on a separation of the adviser from the world he models, and wants the
no-coverage question settled in whichever direction it goes.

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


## C. Usefulness with one estimate

## 4A. One estimate per plan: exploration mixed into his choice

**The mixed rule.** A menu of $m$ plans, each admissible at every episode (the family of §5 qualifies);
**one estimate per plan**, conditioned on the plan being put forward,
$g_k(x)=c_0\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Prop}^x_k]-b_0$; a deterministic tolerance
$\varepsilon_k\in(0,1]$; a constant $p\in(0,1)$. His **choice distribution** is $\pi_k(y)=\ell_k(y)/\sum_{y'}\ell_k(y')$ with
$\ell_k(y)=(g_k(y)-\max_{y'}g_k(y')+\varepsilon_k)_+$; the denominator is at least $\varepsilon_k$. Outside
randomness decides at every episode: with probability $p$ an **exploration episode**, the plan drawn
uniformly from the menu; otherwise an **ordinary** episode, the plan drawn from $\pi_k$. The plan put
forward, $a_k$, is executed: he proceeds at every episode and there is no test. $\mathcal Q^x$: the episodes
at which $x$ is put forward; $\mathcal E^x\subseteq\mathcal Q^x$: its exploration occasions; $\mathcal O$:
the ordinary episodes. The record settles $\mathrm{Prop}^x_k$ and need not say which episodes were
explorations.

*By construction*, surely: **(B2)** $g_k(x)\le g_k(a_k)+\varepsilon_k$ for every plan $x$ at every ordinary
episode, $\pi_k$ being supported on the plans within $\varepsilon_k$ of the best. And the **exploration
odds**, the chance given the day's prices and that $x$ is put forward that the episode is an exploration,
$$\theta_k(x)=\frac{p/m}{p/m+(1-p)\,\pi_k(x)}\in[\theta_{\min},1],\qquad\theta_{\min}=\frac{p/m}{p/m+1-p},$$
are a continuous function of the prices of day $d_k$ and an expressible feature of them: sums, products,
maxima and one reciprocal with the floor $(p/m)\varepsilon_k$ (*the proof assistant*: [ref], [ref], [ref];
assembled for two plans in [ref], for $m$ plans on paper). Continuity of $\pi_k$ is what lets $\theta_k$
be a trader's stake. A $\pi_k$ supported on the plans admissible at $k$ jumps where admissibility is a
threshold in prices, hence the menu admissible at every episode; the general case needs admissibility to
enter $\ell_k$ continuously, through the margin $(\alpha_k-c_k(y))_+$, and would give the theorem for plans
whose margin stays away from $0$. Not done.

**Lemma W (the price-weighted called-off lemma)** *(the proof assistant: [ref], [ref], [ref],
[ref], from [ref])*. A family of called-off bets on $Y_k\in[0,1]$ with forecast $f_k$
and realised occasions $r$, settled within a lag; a **weight** $W_k$, a feature of rank at most $d_k$ whose
value $w_k$ on his market lies in $[0,1]$. The **weighted test traders** are the family's account traders
with the stake of episode $k$ multiplied by $W_k$ ([ref]). If none exploits his market, for every
$\gamma>0$ there is $B$ with
$$\sum_{k<n}w_k\mathbf 1_{r_k}\,(Y_k-f_k)\ \le\ B+\gamma\sum_{k<n}w_k\mathbf 1_{r_k}\qquad\text{for all }n,$$
and likewise for $f_k-Y_k$ when the meshes tend to infinity. So where the weighted realised mass
$\sum_kw_k\mathbf 1_{r_k}$ diverges, the weighted averages of $Y-f$ and of $f-Y$ over the realised occasions
have $\limsup\le0$; with no hypothesis on the mass, both sums are $o(n)$.

*What is asked of the weight.* Rank at most $d_k$: it may depend on the prices of the forecast day, the
forecast $f_k$ under test included (a trader's stake on day $d_k$ is a function of that day's prices, and
the proof never separates weight from forecast); it cannot depend on what episode $k$ turns out to be. Value
in $[0,1]$, on his market only: this keeps an episode's weighted gain at least $-3$ and gives
$(w_kz_k)^2\le w_k\mathbf 1_{r_k}$ for the signed error $z_k$, which is what puts the weighted mass in the
normaliser. No lower bound. *Proof.* The lemma's ([ref], [ref]) with per-episode
gain $w_kz_k$ ([ref], [ref]). That the weighted test traders are in the class of
[ref] Theorem E1′ is its Proposition 4 with one more factor per coefficient, if $W_k$ is computable
from $k$ in time polynomial in $d_k$: argued here, checked by nothing.

## 4B. Usefulness with one estimate

$\mathcal H_k$: everything generated before the draw of episode $k$ ([ref] §1). $g_k$, $\pi_k$,
$\theta_k$ are functions of the prices of day $d_k$, hence $\mathcal H_k$-measurable.

- **(D) The draw.** $\Pr(k\in\mathcal E^y\mid\mathcal H_k)=p/m$ and
  $\Pr(k\in\mathcal O,\ a_k=y\mid\mathcal H_k)=(1-p)\pi_k(y)$, for every plan $y$.
- **(G) Generation lag.** $S_k$ and the label of episode $k$ are $\mathcal H_{k+\Delta+1}$-measurable.
- **(LB) The label is not seen.** On $\{a_k=y\}$,
  $\mathbb E[S_k\mathbf 1_{\mathcal E^y}(k)\mid\mathcal H_k,a_k]=\theta_k(y)\,\mathbb E[S_k\mid\mathcal H_k,a_k]$:
  given everything before the draw and the plan put forward, the mean score is the same whether the episode
  is an exploration or his own choice. A hypothesis on the environment, of the kind of T1's (vi). It holds
  by construction where $a_k$ is drawn from the mixture $p/m+(1-p)\pi_k$ and the label is drawn, with odds
  $\theta_k(a_k)$ and fresh outside randomness, only after the score is generated.

**Lemma T (a strong law with normaliser $n$)** *(paper)*. Let $|Z_k|\le1$ be
$\mathcal H_{k+\Delta+1}$-measurable with $\mathbb E[Z_k\mid\mathcal G_k]=0$,
$\mathcal H_k\subseteq\mathcal G_k\subseteq\mathcal H_{k+1}$. Then $n^{-1}\sum_{k<n}Z_k\to0$ with
probability one. *Proof.* For each residue $i$ modulo $\Delta+1$, along $k_j=i+j(\Delta+1)$ with
$\mathcal E_j:=\mathcal G_{k_j}$, $Z_{k_j}$ is $\mathcal E_{j+1}$-measurable with
$\mathbb E[Z_{k_j}\mid\mathcal E_j]=0$; [ref] Lemma 1 for $Z_{k_j}/(j+1)$ (variances at most
$(j+1)^{-2}$) and Lemma 2 with $b_j=j+1$ give $J^{-1}\sum_{j<J}Z_{k_j}\to0$; add the residues. $\square$ The
normaliser is $n$: the random, price-dependent masses $\sum\theta_k\mathbf 1_{\mathcal Q}$ never normalise a
martingale. Three applications, each on all of $\Omega$ outside a null set:

- **(T1) densities**, from (D): $Z_k=\mathbf 1_{\mathcal E^x}(k)-p/m$ and $\mathbf 1_{\mathcal O}(k)-(1-p)$
  give $|\mathcal E^x_n|/n\to p/m$, $|\mathcal O_n|/n\to1-p$, $\rho_n\to p$.
- **(T2) balance**, from (D): the same $Z_k$ times $y_k=(g_k(x)+b_0)/c_0$; the averages of $g(x)$ over
  $\mathcal E^x$ and over $\mathcal O$ each differ from its average over all episodes by $o(1)$.
- **(T3) transfer**, from (D) and (LB): $\mathcal G_k=\sigma(\mathcal H_k,a_k)$,
  $Z_k=\bigl(\mathbf 1_{\mathcal E^y}(k)-\theta_k(y)\mathbf 1_{\mathcal Q^y}(k)\bigr)(S_k-g_k(y))/c_0$. By
  (D) and Bayes $\Pr(k\in\mathcal E^y\mid\mathcal H_k,a_k=y)=\theta_k(y)$, so the estimate's term has mean
  zero; the score's has by (LB).

**Theorem U1** *(the proof assistant: [ref], from [ref], [ref], [ref])*.
Under the mixed rule suppose: no test trader weighted by $\theta(x)$, upper side, or by $1-\theta(y)$, lower
side, exploits his market; the record settles the sentences within the lag and reads the normalised score,
and the meshes tend to infinity (the fields of [ref]); (B2) at ordinary episodes; the transfers
(T3) for every plan; balance of $g(x)$; $\mathcal E^x$ and $\mathcal O$ of positive density;
$\limsup\langle\varepsilon\rangle^{\mathcal O}_n\le\bar\varepsilon$, $\limsup\rho_n\le\bar\rho$. Then
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\Bigr)\le\bar\varepsilon+\bar\rho\,c_0 .$$
For the run, where the hypotheses on the market and the record stand: under (D), (G) and (LB), with
probability one the bound holds for every plan of the menu with $\bar\rho=p$. No test, and no hypothesis on
which plans he chooses.

*Proof.* The chain of Theorem U with $g^{\rm exp}=g^{\rm own}=g$ and $\mathcal P$ all episodes. (1): Lemma W
with weight $\theta(x)$ on $\mathcal Q^x$ gives
$\sum_{k<n}\theta_k\mathbf 1_{\mathcal Q^x}(S_k-g_k(x))\le o(n)$; (T3) turns it into
$\sum_{\mathcal E^x}(S_k-g_k(x))\le o(n)$; divide by $|\mathcal E^x_n|\ge cn$. (4): for each $y$, Lemma W,
lower side, with weight $1-\theta(y)$ on $\mathcal Q^y$ and (T3) with the sign changed give
$\sum_{k<n,\,k\in\mathcal O,\,a_k=y}(g_k(y)-S_k)\le o(n)$; sum over $y$. A plan seldom chosen contributes
$o(n)$ and needs no divergence. (2) is (T2), (3) is (B2), (5) is [ref]. $\square$ *Surely*: no
weighted test trader exploits (as §4A), (B2), Lemma W. On $G_{\rm rec}$: the record hypotheses. *Almost
surely*, the null set depending on the environment: (T1) to (T3).

**(LB) is needed for this form** *(a sequence-level instance, exact arithmetic)*. $m=2$, $p=\tfrac1{10}$,
scores in $[0,1]$; $z$ scores $\tfrac1{10}$; $x$ scores $1$ when explored and $0$ when it is his own choice.
With $g(x)=g(z)=\tfrac1{10}$: $\pi=(\tfrac12,\tfrac12)$, $\theta=\tfrac1{10}$, and over a period of $20$
episodes (one exploration and nine own choices of each plan) $g(x)$ is the average score of $x$ over
$\mathcal Q^x$ under every constant weight. (D) holds, (LB) fails, and
$\langle S\rangle^{\mathcal E^x}-\langle S\rangle^{\rm all}=1-\tfrac1{10}=\tfrac9{10}$ against
$\bar\varepsilon+p\,c_0=\bar\varepsilon+\tfrac1{10}$.

**Proposition U1′ (without the label)** *(paper; not in the proof assistant)*. Under (D) and (G) alone, let
$A^x_n:=\sum_{k<n}\theta_k(x)\mathbf 1_{\mathcal Q^x}(k)S_k\big/\sum_{k<n}\theta_k(x)\mathbf 1_{\mathcal Q^x}(k)$,
the average score of $x$ over the occasions it was put forward, weighted by the odds. With probability one
$\limsup_n(A^x_n-\langle S\rangle^{\rm all}_n)\le\tilde\varepsilon+p\,c_0$, where
$\tilde\varepsilon:=\limsup n^{-1}\sum_{k<n}(1-\theta_k(a_k))\varepsilon_k$. *Proof.* Lemma W:
$\sum\theta_k\mathbf 1_{\mathcal Q^x}(S_k-g_k(x))\le o(n)$ and
$\sum_k(1-\theta_k(a_k))(g_k(a_k)-S_k)\le o(n)$. Lemma T with (D), for bounded $\mathcal H_k$-measurable
$y_k$, $f_k(\cdot)$: $\sum\theta_k\mathbf 1_{\mathcal Q^x}y_k=\tfrac pm\sum y_k+o(n)$;
$\sum\theta_k(a_k)=pn+o(n)$; $\sum(1-\theta_k(a_k))f_k(a_k)=(1-p)\sum_k\sum_y\pi_k(y)f_k(y)+o(n)$, which for
$f_k=g_k+\varepsilon_k$ is at least $(1-p)\sum_kg_k(x)+o(n)$ by the support of $\pi_k$. With $\bar g_n$,
$\bar S_n$ the running averages of $g(x)$ and $S$: $A^x_n\le\bar g_n+o(1)$, and since $S\ge-b_0$,
$(1-p)\bar g_n\le\bar S_n+p\,b_0+\tilde\varepsilon+o(1)$; so
$\bar g_n-\bar S_n\le p(\bar g_n+b_0)+\tilde\varepsilon+o(1)\le p\,c_0+\tilde\varepsilon+o(1)$. $\square$ On
the instance above $A^x=\tfrac1{10}$. Under (LB), $A^x_n-\langle S\rangle^{\mathcal E^x}_n\to0$.

## 4C. A vanishing exploration share

*(Paper; proofs in outline.)* Exploration probability $p_k\in(0,1)$, deterministic, $p_k\to0$,
$P_n:=\sum_{k<n}p_k\to\infty$; (D) at $p_k$, (LB), $\Delta=0$. The odds
$\theta_k(x)=(p_k/m)/(p_k/m+(1-p_k)\pi_k(x))$ have no lower bound, and Lemma W asks for none.

**Proposition V.** If no test trader weighted by $\theta_k(x)$, upper side, or by $p_k(1-\theta_k(y))$,
lower side, exploits his market, then with probability one
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\frac{\sum_{k<n,\,k\in\mathcal O}p_kS_k}{\sum_{k<n,\,k\in\mathcal O}p_k}\Bigr)\le\bar\varepsilon_p ,$$
$\bar\varepsilon_p$ the $\limsup$ of the $p$-weighted average of $\varepsilon$ over $\mathcal O$: no
exploration cost, the comparison being with his own-choice score *weighted by $p_k$*. If moreover $p_k$ is
nonincreasing,
$\limsup_n\langle S\rangle^{\mathcal E^x}_n\le\limsup_n\langle S\rangle^{\rm all}_n+\bar\varepsilon_p$.
*Outline.* Normalise by $P_n$: a martingale with $|Z_k|\le1$ and conditional variances at most $p_k$ is
$o(P_n)$ almost surely ([ref] Lemmas 1 and 2 with $b_k=1+P_{k+1}$, as in its Proposition C). Lemma W
with weight $\theta(x)$ and the transfer give $\sum_{\mathcal E^x}(S_k-g_k(x))\le o(P_n)$, while
$|\mathcal E^x_n|$ and $\sum_{\mathcal E^x}g_k(x)$ are $P_n/m$ and $\sum_k\tfrac{p_k}mg_k(x)$ up to
$o(P_n)$. Lemma W, lower side, with weight $p_k(1-\theta_k(y))$ and the transfer give
$\sum_kp_k\mathbf 1_{\mathcal O}(k)(g_k(a_k)-S_k)\le o(P_n)$. (B2) holds at ordinary episodes, and the
exploration episodes carry $p$-weight $o(P_n)$ since $\sum_{k<n}p_k^2=o(P_n)$. The last claim is summation
by parts.

**The difference of running averages fails** *(a sequence-level instance, exact arithmetic)*. Blocks
$D_j=[2^j,2^{j+1})$, $j\ge1$: episode $2^j$ explores $x$, episode $2^j+1$ explores $z$, the others (and
episodes $0$, $1$) are his own choice, with exact estimates and tolerance $0$; the exploration share of the
first $2^J$ episodes is $2(J-1)/2^J\to0$. $z$ scores $\tfrac1{10}$; $x$ scores $1$ in the blocks
$j\in[4^i,2\cdot4^i)$ and $0$ in the others. At $n=2^{16}$: $\langle S\rangle^{\mathcal E^x}_n=\tfrac13$,
$\langle S\rangle^{\rm all}_n=\tfrac{67659}{655360}$, difference $\tfrac{452383}{1966080}$; along
$n=2^{4\cdot4^i}$ it tends to $\tfrac13-\tfrac1{10}=\tfrac7{30}$. The environment is not stationary: the
exploration sample spreads evenly over the blocks and the running average is dominated by the last ones.
At $2^{16}$ the own-choice average weighted by $2^{1-j}$ on $D_j$ is $\tfrac{768257}{2129930}\ge\tfrac13$,
as Proposition V has it.



## D. The one-off event with no coverage assumption

# The one-off event with no coverage assumption: N4 in general, and T4

**Standing.** Statements marked *the proof assistant* are declarations of
[ref] ("the file"): statements about kernels
on executed records at every finite number of decisions, with one right-hand side. Statements
marked *paper* are proved here and checked by no machine. Nobody outside has read this text.
Provenance [ref]. Every positive statement below is an additional probabilistic model and no
consequence of logical induction. All names are provisional.

## 1. Setting

**Causal form (paper).** Generation rules as [ref] (D3): the environment is the
selection, execution and record rules with a law for their outside inputs; the adviser's rule
gives his proposal at episode $k$ from the prices $P_{d_k}=\Lambda(D_{\le d_k})$ and the history
$h_k$, and may use outside draws of his own. The listed event is *observed when it occurs*: a
record atom whose positive literal enters the stage on the day the event occurs and stays. The
reference plan is slot $0$; a **departure** at a history $h$ is the execution of a slot $a\neq0$.

**Kernel form (the proof assistant).** A decision is an episode; the executed record $p$ is the list of
(executed act, observation that followed); an environment is a kernel $\kappa(p,a,\cdot)$ on a
finite observation type ([ref]); the event is a predicate $E$ on records closed under
extension; [ref] is its probability $n$ decisions on. A [ref] gives a law over
(act, next bookkeeping state) from the record and the bookkeeping state and reads nothing of
the kernel; [ref] is the deterministic rule $d$. The kernel does not read the bookkeeping:
his outside draws reach the world only through the executed act.

**Between them (paper, argued).** Where the rule reads the revealed record and draws
independent of the environment's, the conditional law of the next revealed entries given the
revealed record and the executed act does not depend on the rule: a causal environment with
hidden state induces a kernel on revealed records, also when it reads his prices, a function of
the revealed stages. **Assumed of the event:** closure under extension only; [ref] (some
observation equals [ref]) is "observed when it occurs"; the witnesses use the event of
[ref], which the reference act cannot bring about.

## 2. N4 as proved

**Surgery.** $\kappa[S,\rho]$ is the kernel $\rho$ at the record-and-act pairs in $S$ and
$\kappa$ elsewhere ([ref]). [ref] is the one pair $(h,a)$; [ref] is every pair whose
act is not the reference act. $\mathrm{hit}_\kappa(S)$ is the probability under $\kappa$ that
the rule executes at a pair in $S$ within the next $n$ decisions ([ref]).

**Theorem N (the proof assistant, [ref]).** Let $\rho$ give the observations that complete the event
total mass at least $q$ at every pair in $S$. For every protocol, $n$, record and state,
$$q\cdot\mathrm{hit}_\kappa(S)\ \le\ \Pr\nolimits_{\kappa[S,\rho]}(E\text{ within }n).$$
The left side is computed in the unmodified environment and has the same value in the modified
one (*the proof assistant*, [ref]). *Proof.* Backward induction on $n$. At a step whose act lies in $S$
the modified kernel is $\rho$, and the event once complete has probability $1$ thereafter
([ref]); at any other step the kernels are equal and the induction hypothesis applies.
$\square$ Nothing is used of $\kappa$ beyond its being a kernel. With [ref], the kernel that
gives [ref] with probability $1$, and an event that [ref] completes, $q=1$ ([ref]).
**"Agrees on everything revealed":** the two kernels are equal at every pair outside $S$, so a
record no step of which was taken at a pair in $S$ has the same likelihood under both (*the proof assistant*,
[ref]); for $S=\{(h,a)\}$ they differ only in the observation that follows $a$ at $h$. In
the causal form (*paper*) the modified record rule copies the actual one and, on the day after
slot $a$ is executed at $h$, also adds the event's literal; realisation by realisation the two
coupled runs have the same stages, prices, proposals and executions up to that execution.

**Randomised rules.** *the proof assistant*, [ref]: from $(h,b)$ the event's probability in
$\kappa[\{(h,a)\},\rho]$ is at least $q$ times the probability that the rule executes $a$ at
$h$. *the proof assistant*, [ref]: if a class of kernels is closed under $\kappa\mapsto\kappa[S,\rho]$
and the event's probability is at most $\beta$ in every member, then
$q\cdot\mathrm{hit}_\kappa(S)\le\beta$ in every member. *the proof assistant*, [ref]: over all kernels
and $S$ = [ref], the probability of executing any act other than the reference act within
$n$ decisions is at most $\beta/q$ under every kernel. A randomised rule is thus not forced
onto the reference plan history by history; its total probability of ever departing is forced
below $\beta$ ($q=1$). *Paper:* an environment may make any path of records certain, so along
every path the chance $1-\prod_i(1-\pi_i)$ of departing somewhere, $\pi_i$ his probability of
departing at its $i$-th record, is at most $\beta$; it comes from his own outside draws.
**Deterministic rules.** For a forward path $t$ from $p$ whose acts are those of $d$
([ref]), ending at $h$ = [ref], of probability [ref] under $\kappa$: *the proof assistant*,
[ref], the event's probability from $p$ in $\kappa[\{(h,d(h))\},\rho]$ is at least
$q\cdot$[ref]. *the proof assistant*, [ref]: if the event's probability from $p$ is at most
$\beta<q\cdot$[ref] in every $\kappa[\{(h,a)\},\rho]$, $a$ not the reference act, then
$d(h)$ is the reference act; with $t=[\,]$, a bound $\beta<q$ on the probability from $h$
forces the reference act at $h$. *the proof assistant*, [ref]: the observed event, $q=1$.

**T1's conditions on the modified record (paper).** [ref] §5, T1 (i) to (vi).
(i): the event's literal is revealed at once and everything else as before; the stages stay
consistent provided the event's atoms are logically independent of the other record atoms, a
condition on how the event is listed. (ii), (iii), (v), (vi): the selection, execution and
coin rules and every score are unchanged; the surgery reads the executed slot and not the
label. (iv) is about the tail: after the event the modified environment continues as the
actual one; an environment in which the event ends the record fails (iv) in any case.

**N4 (as proved).** For every rule that reads the revealed record and his market, every history
$h$ at which it executes $a\neq0$ with positive probability, and every $b<1$: the modified
environment agrees with the actual one in the sense above, meets T1's conditions where the
actual one does (given the independence of the event's atoms), and gives the event conditional
probability $1>b$ given that $h$ is reached and $a$ executed. Unconditionally its probability
is at least that of reaching $h$ and executing $a$ in the actual environment. For a
deterministic rule, the environment that also produces the entries of $h$ with probability $1$
gives the event probability at least $q$ from the start; in the causal form $q\cdot2^{-c}$,
$c$ the number of coin draws in $h$, which are not the environment's to fix ([ref]
(H2)). *the proof assistant* for surgery at one pair; *paper* for the causal form, T1 and the last environment.

**The restriction shown necessary.** By [ref], a class over which a rule has a bound
$\beta<1$ is closed under no surgery at pairs the rule reaches with probability above
$\beta/q$ in some member: it must tie the event's conditional law after his departures to
something fixed in advance, a restriction on the event's dependence on his acts. §4 (b) ties
it to a number, §4 (c) to the earlier record.
**Proposition C (paper; a converse for classes defined by caps).** Let $s(p,a)\in[0,1]$, $0$
at the reference act, and $\mathcal K_s$ all kernels giving the observations that complete the
event mass at most $s(p,a)$ after $a$ at $p$ (each record admitting a completing and a
non-completing observation). For a deterministic rule $d$,
$$\sup_{\kappa\in\mathcal K_s}\Pr\nolimits_\kappa(E\text{ within }n)=\max_{t}\Bigl(1-\prod_{i}\bigl(1-s(p_i,d(p_i))\bigr)\Bigr),$$
over forward paths of length at most $n$ that follow $d$ and do not complete the event, $p_i$
their records. *Proof.* One step with completing mass $m\le s$ gives at most
$m+(1-m)\max_oV\le s+(1-s)\max_oV$, $V\le1$ the value from the next record; mass $s$ on a
completing observation and $1-s$ on the maximising one attains it. Induct on $n$. $\square$
Since $1-\prod(1-s_i)\ge\sum s_i-\tfrac12(\sum s_i)^2$, for these classes the budget rule of
§4 (b) is necessary and sufficient up to second order ([ref]: equality).

## 3. Does being a market help?

**No (paper).** By [ref] Theorem E1′ the market is one function $\Lambda$ of the
revealed stages, and (a) no trader of the class exploits it along *every* stage sequence. Run
the same $\Lambda$ and rule in the actual environment and the modified one. Realisation by
realisation the stages agree up to the execution of $a$ at $h$ (§2), so the prices
$\Lambda(D_{\le n})$, every trader's holdings and wealth, and his proposals agree up to there.
Both stage sequences are consistent, so E1′ (a) holds along both, while the event's
probabilities differ by at least $q$ times the probability of reaching $(h,a)$. So no property
of his market that holds along every stage sequence, non-exploitation by any class included,
bounds the event before a record entry distinguishes the two environments, and the first such
entry is the event. A rule that reads the market is a rule on the revealed record: in the file,
an arbitrary [ref] (§2), and no separate declaration carries content.
**What a market can give:** statements about averages over infinitely many realised occasions
(T1's inequalities are limits superior), once feedback of a kind recurs; an event that occurs
at most once supplies at most one occasion. A deductive process proving facts about the
environment's rule would be a model of the world supplied as axioms: coverage in another form.

## 4. T4: three candidates

**(a) Foresight.** *Rule:* he departs with $a$ at $p$ only if no trader holding at least a
share $w$ of the wealth in his market prices the event, given the departure, above $\theta$.

- *Unconditionally: refuted.* Shares and prices are functions of the revealed stages; by §2 and
  §3 the rule never departs or has an environment in which a departure brings the event with
  conditional probability $1$. *With no budget: refuted* ([ref]).
- *What it reduces to (the proof assistant, [ref]).* Let $S(p)$ be the traders with standing and
  $\pi_\nu(p,a)$ their prices. If ([ref]) at every record and act some trader of $S(p)$ prices
  at least the true one-step rise of a $U\ge\mathbf 1_E$, and he keeps the sum of
  $\max_{\nu\in S(p)}\pi_\nu$ over executed acts within $\Lambda$, then
  $\Pr(E\text{ within }n)\le U([\,])+\Lambda$ for every $n$. *Assumed about the world:* [ref].
- *Verdict: coverage under another name, with a gap.* [ref] asks that a valid upper bound on
  the event's rise always has standing. T3′ gets that from a likelihood ratio, a non-negative
  supermartingale under the truth. A wealth share is none: a trader that prices the event high
  and trades on it pays on every clean occasion on which the bet is live, and non-exploitation
  says nothing at a finite time. Shares are posteriors when traders are full laws staking Kelly
  fractions against the wealth-weighted mixture: that is T3′ ([ref]).
  Foresight is (b) with the charge read off traders, under a hypothesis no market supplies.

**(b) Partial coverage.** **Theorem P (the proof assistant, [ref]; one kernel, [ref] and
[ref]; for a [ref], [ref]).** Let $(\kappa_i)_{i\in I}$ be kernels over any
index set, $U_i\ge\mathbf 1_E$ functions on records, and $c$ one function with
$$\sum_o\kappa_i(p,a,o)\,U_i((a,o)::p)-U_i(p)\ \le\ c(p,a)\qquad\text{for all }i,p,a .$$
If the protocol complies with the budget $\Lambda\ge0$ ([ref]), then for
every $i$ and $n$, $\Pr_{\kappa_i}(E\text{ within }n)\le U_i([\,])+\Lambda$. No exclusion term,
no prior, no finiteness of $I$; nothing is inferred; the potentials may differ and only the
charge is shared. *Proof.* That of [ref] without the case split on
membership. $\square$ Superharmonicity of $U_i$ under the reference act is what lets $c$ be $0$
there; the bound does not use it.

- *Assumed about the world:* the displayed inequalities and nothing else. With $U=\mathbf 1_E$:
  the reference act does not complete the event, and after $a$ at $p$ the completing
  observations have mass at most $c(p,a)$. Nothing about her, the scores, the prices or any
  other coordinate; the laws may be non-computable, non-stationary and mutually singular. It
  is the restriction §2 shows unavoidable, as a number (Proposition C).
- *Still assumed.* (1) The reference plan is covered: $U([\,])$ bounds the event under it.
  (2) The record carries what the event depends on, outstanding effects of earlier acts
  included. (3) His computation is no act: the cap holds whatever he computes, the world
  reading his prices included, and his outside draws reach the world only through what is
  executed. (4) $c$ does not fall with evidence: a false high cap blocks for ever. (5) $c$
  comes from outside his market (§3). *Verdict: proved, with a witness.*

**(c) Recognisable kinds with precedent.** *Rule:* kinds are functions of the revealed record
fixed in advance; he uses a kind at most $m$ times in his lifetime, and only after $n$
occasions of it were observed clean. *With no precedent: refuted* by §2. *Transfer condition*
(X): the outcomes of the $n$ precedents and of his $m$ potential uses are exchangeable.

- **Proposition R (paper; independent case *the proof assistant*, [ref], [ref]).**
  Under (X), $\Pr(\text{the precedents are clean and some use is not})\le\frac m{n+m}$, with
  equality when exactly one occasion is unclean. *Proof.* Given $k\ge1$ unclean outcomes among
  the $n+m$, their positions are a uniform $k$-subset, all among the $m$ uses with probability
  $\prod_{i<k}\frac{m-i}{n+m-i}\le\frac m{n+m}$. $\square$ For independent occasions with one
  unknown chance $t$ of being clean, $(n+m)\,t^n(1-t^m)\le m$ for every $t\in[0,1]$: the last
  $m$ of the terms $1,t,\dots,t^{n+m-1}$ have average at most that of all.
- *Anytime.* Over kinds with $\sum_jm_j/(n_j+m_j)\le\Lambda$ the event occurs on some use,
  ever, with probability at most $\Lambda$ (union bound). His own clean uses buy nothing: $M$
  lifetime uses give $M/(n+M)$. The bound is on the joint event; given clean precedents the
  conditional probability on a use can be near $1$.
- *Is it coverage?* A restriction on environments, as §2 requires (surgery at his use alone
  breaks (X)), and no cap: within the class the event's chance at his use given the record has
  no bound below $1$, so Theorem P does not apply. No number and no model is assumed; a
  symmetry is. *Where it bites:* precedents he did not produce are occasions on which another
  acted, and (X) says his doing it is like their doing it; the environment in which the act is
  harmless from others and catastrophic from him is the surgery of §2. Precedents he produced
  were unprotected uses and are counted in $M$. *Verdict: proved under (X)*; paper for
  exchangeable occasions, the proof assistant for the independent case.

## 5. The weakest assumption

By §2 an anytime bound needs a restriction on how the event depends on his acts. The weakest
form found is the hypothesis of the existing [ref] (*the proof assistant*; its candidate-set map
is arbitrary) read for one law:

> **(W)** There are a function $c$ of the revealed record and the act, and $\delta$, such that
> under the true law the probability that he is ever at a record where $c$ is less than the
> true one-step rise of some $U\ge\mathbf 1_E$ is at most $\delta$.

Then $\Pr(E\text{ within }n)\le U([\,])+\Lambda+\delta$ at every $n$ for a rule keeping the
executed charges within $\Lambda$. In (b) $\delta=0$ by prior knowledge of a cap; in T3′
$\delta$ comes from Bayes over a class containing the truth; in (c), for independent occasions,
from the precedents: a charge $\lambda$ per use once they are clean fails with probability at
most $(1-\lambda)^n$, giving the weaker $m\lambda+(1-\lambda)^n$ (*paper*). For classes defined
by caps, (W) with $\delta=0$ is necessary up to second order (Proposition C).
*How much less than "the true law is among his models":* (W) concerns one coordinate of the
observation, the event; one step; an inequality, not a law; no model of her or of anything
else, no prior, no class, no computability of the world. It is still a prior assumption about
the world, and by §3 his market cannot discharge it.
*What of the embeddedness worry remains:* (i) the split between act and computation: the event
may depend on what he computes only within $c$; (ii) his outside draws are hidden from the
world until executed; (iii) a reference plan exists whose risk is known; (iv) in (c), the world
does not distinguish his acts from the precedents'. (W) does not ask that he model a world that
contains him; it asks that the world's response to his acts, on one coordinate, be bounded.

## 6. Witnesses (the proof assistant, [ref])

Two-act worlds of [ref]; the rule [ref] executes [ref] at
the record "reference act, observation [ref]" and the reference act elsewhere.

| declaration | numbers |
|---|---|
| [ref], [ref] | $r=\tfrac12$, $q=\tfrac1{10}$: the event has probability $\tfrac1{20}$ two decisions on; the path to that record has probability $\tfrac12$ |
| [ref], [ref], [ref] | surgery at that record and [ref] with [ref]: probability $\tfrac12$, and at least $\tfrac12$ at every later number of decisions; the kernels are equal elsewhere |
| [ref], [ref] | the hypotheses of [ref] and [ref] hold of the always-reference rule, $q=1$, $\beta=0$ |
| [ref] | every [ref] with $q\le\tfrac1{10}$; charge $\tfrac1{10}$ on [ref], $0$ on the reference act; budget $\tfrac1{10}$; probability at most $\tfrac1{10}$ at every $n$ |
| [ref], [ref], [ref] | $\tfrac1{10}$ in the member $r=1$; $\tfrac1{20}$ in the member $r=\tfrac12$; [ref] with one standing member whose price is the charge |
| [ref] | $t=\tfrac9{10}$, $n=9$, $m=1$: probability $\tfrac{387420489}{10^{10}}$, bound $\tfrac1{10}$ |

## 7. What this does not establish

- That [ref] and [ref] are the probabilities of the sets of paths they are read as: by their
  recursions, in no declaration. The infinite horizon as a measure on infinite records
  ([ref] §1 gives the route). The passage from a causal environment to a kernel on
  revealed records (§1): argued; it fails for a rule whose outside draws the environment reads.
- Proposition C is for deterministic rules and classes defined by caps alone. The classes that
  admit a bound are not characterised; whether an assumption weaker than (W) suffices is open.
- That any cap, any kind, or (X) holds of a real situation; that a cap is computable; that a
  rule complying with a budget is useful. The family witness's members are stationary. Nothing
  here bounds the event for an adviser whose only resource is his market.

## E. What we would like from you

1. **Section C.** Is the price-weighted lemma as stated what its proof sketch supports? Is
   Lemma T (the transfer from the odds-weighted pooled sample to the exploration sub-sample)
   correct, with its three assumptions (the law of the draw, the bounded generation lag, and
   the label condition)? Does assigning the label after the score settles make the label
   condition hold by construction, including indirect effects through later records and his
   later behaviour? Is the usefulness theorem's conclusion correctly stated, with which parts
   hold surely and which almost surely? Is Proposition V (vanishing exploration, weighted form)
   right in outline, and what would a full statement need?
2. **Section D, the negative result.** Is the surgery argument correct: a lower bound on the
   event's probability in a modified environment, the class bound, and the forcing of the
   reference act for a deterministic rule? Is the claim that being a market does not help
   (prices agree in the two environments up to the departure) correctly argued? Does the
   causal form need more than is said (in particular the independence of the event's atoms
   from the rest of the record)?
3. **Section D, the positive candidates.** Are the three verdicts right: foresight is coverage
   under another name; partial coverage by one certified charge shared by a family of laws
   gives a bound with no exclusion term; precedent is a restriction on environments? Is "a
   charge on (record, act) that under-bounds the true one-step rise with probability at most
   delta" really the weakest assumption in sight, and can you state a weaker one that still
   gives an anytime bound, or argue that none exists? How much of the embeddedness worry
   remains under that assumption?
4. **Errors and overclaims** anywhere, and anything stated more strongly than its proof.

Where you recommend a change, write the statement you would use.
