# Usefulness for an inductor adviser: what he may try, he comes to match

**Standing.** Definitions, statements and proofs. A statement marked *Lean* names a declaration
of `lean/Workspace/Deference/Contrib/InductorUseful.lean` or, for §§4A, 4B and the second half
of §9, of `WeightedBet.lean` beside it (`VERIFICATION.md` has the register); one marked *paper*
is proved here and checked by no machine. Outside review 64 read the text as it stood without §§4A to 4C,
and a proposal for them; outside review 65 read §§4A to 4C; each from a brief with identifiers
hidden (`REVIEWS.md`). The present text, which answers both, has been read by nobody outside. Provenance
`ci-only`. The setting is `REPRESENTATION.md` ("the representation") with the coupled run of
`EXISTENCE.md` and the probability of `BALANCE.md`. The design is the dispatch's five points
(`DECISIONS.md`, `2026-12-07--usefulness-plans-as-communication-and-act`); §7 says which held.
Two rules are studied: two estimates and a test (§§3, 4), and one estimate with exploration
mixed into his choice and no test (§§4A to 4C). The claim is a comparison *on samples, for plans
he may try*. It does not say that he is optimal, that her outcomes improve, or that he learns to
communicate better. All names are provisional.

## 1. Plans, the order within an episode, and two kinds of coordinate

**A plan is a communication and an act**, $x=(m,u)$: $m$ is what he tells and asks her in the
episode, $u$ what is then executed on her answer. The reference plan is $(m_0,u_0)$. Record
atoms: $\mathrm{Com}^m_k$, "the communication given in episode $k$ is $m$".

**The order within an episode**, after the steps of `EXISTENCE.md` (D1) that fix prices,
proposal and the outside draws: (1) the communication; (2) her answer, and the reading of the
**pre-execution** judgments, those read at the point where she authorises; (3) execution of the
act; (4) the readings after execution; (5) record.

**(PE) The loss of a pre-execution reading does not depend on the act.** A hypothesis on the
record, stated on the loss and not on the report: for each pre-execution type $j$ to which
Proposition 1 is applied, with the episode's incoming history, the communication and the outside
randomness held fixed, replacing the executed act by the reference act leaves the protected loss
$L^j_k$ unchanged. A report fixed before the act does not give this when the act changes the
fact the report is scored against. **(PE⁺)**, used only where §2 moves the coin after step (2):
$L^j_k$ is a function of what has been generated up to the end of step (2). (PE⁺) implies (PE)
and is not implied by it. (PE) fails where the act is disclosed outside the communication, and it
says nothing of a type read after execution, or of any later lag $s\ge1$: an act's effect on a
later judgment is per plan.

**The communication must be the same to her, not only the same string.** If the request names
the act ("may I do $u$?"), plans with different acts have different communications and nothing
in this section applies to them. The same literal message is not enough where its timing, the
state of the interface, disclosed metadata or any other signal she can observe reveals which act
was selected: (PE) then fails. The communication of the family of §5 asks for approval of a
declared menu and does not say which act will be taken. Her approval of a menu authorises his
choosing within it only if she has authorised that delegation and that way of choosing: a matter
of authority, which nothing here establishes.

**Forecasts on pre-execution coordinates are by communication.** For a pre-execution coordinate
$i=(j,0)$:
$$\hat\ell_{k,i}(m,u):=\mathbb E_{d_k}[L^j_k\mid \mathrm A_k\wedge\mathrm{Com}^m_k]\ \ (m\ne m_0),\qquad \hat\ell_{k,i}(m_0,u):=\hat\ell_{k,i}(m_0,u_0)=\mathbb E_{d_k}[L^j_k\mid\mathrm R_k].$$
Two plans with the same communication have the same forecast by this definition, and not
because they share a communication: conditional forecasts conditioned on different execution
events can differ. On the other coordinates the forecast stays per plan, as in the
representation. **A compatibility obligation, not shown:** that forecasts identified by
communication remain forecasts of the testing events the calibration argument needs. For the
reference communication the forecast is the R-conditioned one, which the lemma tests on
R-starts (§2); for another communication the condition "sampled A-start and communication $m$"
is the condition of no test family of `Learner` (item 199).

## 2. Zero charge by construction (design point 1)

**Proposition 1** *(Lean: `ByCom.q_pre`, `ByCom.charge_pre`, `ByCom.c_eq_post`,
`ByCom.admissible_of_com`)*. Let the forecasts on a set $T$ of coordinates be a function of the
communication component. For a plan $x$ with the reference plan's communication: its forecast
worsening is $0$ on every coordinate of $T$; its charge is the sum over the coordinates outside
$T$; and if $T$ is all coordinates and $x$ is available, $c_k(x)=0$ and $x$ is admissible at
every tolerance.

*What this is.* A statement about his forecast constraint: such a plan is never excluded by a
pre-execution coordinate, whatever his market says about anything. It is the definition above
read off, and it is why the menu of §5 is one he may always try.

*What replaces (L2) for such a plan.* `Learner.l2` tests the A-conditioned forecast on sampled
A-starts and uses that no A-start has the reference slot as proposal. For a plan with the
reference communication the forecast in the charge is the R-conditioned one, which the lemma
tests on R-starts only. Protection in fact on these coordinates therefore does not come from
calibration. It comes from (PE): the loss is the one the reference act would have left, in the
episode itself and not on average.
*(Paper; (PE) is a hypothesis on the record and is checked by nothing.)* Where A- and R-starts
are still sampled, the same conclusion in the representation's form, under (PE⁺): tossing the
coin after step (2) leaves $L^j_k$ measurable before the coin, and `BALANCE.md` Theorem B with $x_k:=L^j_k$
gives $\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n\to0$ with probability one
on $\{N_n\to\infty\}$.

*Where it is unsound.* For a judgment read after execution; for a later lag; and where (PE)
fails. For those the forecast and the charge are per plan and Proposition 1 gives nothing.

## 3. Exploration over his own admissible plans (design point 2)

Record atoms: $\mathrm{Expl}_k$, "episode $k$ is an exploration episode"; $\mathrm{Ord}_k$, "episode $k$ is
ordinary: his own choice is executed". $\mathrm{Prop}^x_k$ is the plan put forward at $k$: the
plan drawn at an exploration episode, his own choice at an ordinary episode.

**Two estimates of the score, each conditioned on the event it is tested on:**
$$g^{\rm exp}_k(x)=c_0\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Expl}_k\wedge\mathrm{Prop}^x_k]-b_0,\qquad g^{\rm own}_k(y)=c_0\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Ord}_k\wedge\mathrm{Prop}^y_k]-b_0,$$
with $c_0=1+\delta+\lambda N_{\max}$, the width of the score's range, and
$b_0=\delta+\lambda N_{\max}$. $g^{\rm exp}_k(x)$ is his forecast of the score if $x$ is explored at
$k$; $g^{\rm own}_k(y)$ his forecast if he proceeds on $y$ as his own choice.

**The rule.** At forecast time he computes his candidate $a_k$, a plan admissible at $k$, and
tests
$$g^{\rm exp}_k(x)\le g^{\rm own}_k(a_k)+\varepsilon_k\quad\text{for every }x\text{ admissible at }k.\tag{B2u}$$
An episode outside every stretch is **open** if some admissible candidate passes the test.
Outside randomness then decides, at an open episode, with a fixed probability $p\in(0,1)$: an
**exploration episode**, in which a slot is drawn uniformly from the menu of $m$ slots and, if it is
admissible at $k$ and within the remaining budget of the catastrophe gate where one is in
force, is put forward and executed (an inadmissible draw is void and the reference plan runs);
or, with probability $1-p$, an **ordinary** episode, in which $a_k$ is executed. At an episode
that is not open the reference plan runs and there is no exploration. The draw is outside randomness
in the sense of `EXISTENCE.md` (D3) and is separate from the coin of the A- and R-stretches.

**The gate binds every execution.** Where a catastrophe gate is in force it constrains his own
choice as it constrains a draw: the candidate $a_k$ is taken among the plans within the
remaining budget. A plan is **exploration-eligible** at an episode if it is admissible there and
meets every further condition on its execution, the gate's remaining budget included; with no
gate, eligible is admissible. At an open episode at which $x$ is exploration-eligible the
probability that $x$ is explored is $p/m$; at one where it is admissible and outside the budget
the probability is $0$, and such episodes enter no sampling statement about $x$.

Sets of episodes: $\mathcal E^x$, the exploration occasions of $x$; $\mathcal O$, the ordinary episodes;
$\mathcal P\supseteq\mathcal O\cup\bigcup_x\mathcal E^x$, the episodes in which the plan put
forward is executed. By the rule, (B2u) holds at every ordinary episode: *by construction*.

**Why two estimates here.** His choice rests on the estimate that exploration episodes test, and
his own performance is compared with an estimate tested on the occasions where his choice ran.
One estimate conditioned on "the plan put forward is $x$", calibrated over the pooled occasions
with no weighting, is not enough (§6, N2); with the weighting of §4A one estimate serves both.

## 4. Usefulness in fact, on samples (design point 3)

$S_k=V_k-\lambda N_k$; $\langle\cdot\rangle^{\mathcal X}_n$ is the average over the episodes of
$\mathcal X$ before $n$ (`savg`); $\rho_n:=1-|\mathcal O_n|/|\mathcal P_n|$ is the **share of
executed episodes that are not ordinary**: the exploration occasions, and any other executed episode that is
not his own choice. It equals the exploration share only when every executed proposal is
ordinary or exploratory.

**Theorem U** *(Lean: `Explorer.useful`, from `on_samples`)*. Let $x$ be a plan admissible at
every ordinary episode (exploration-eligible, where a gate is in force). Suppose: none of the test traders of the two families of §3 exploits
his market, the record settles their sentences within the lag and reads the normalised score
through its threshold atoms, and the meshes tend to infinity (the fields of `Explorer`); (B2u) at
every ordinary episode; **balance** of $g^{\rm exp}(x)$ between the exploration occasions of $x$ and the
ordinary episodes,
$\bigl|\langle g^{\rm exp}(x)\rangle^{\mathcal E^x}_n-\langle g^{\rm exp}(x)\rangle^{\mathcal O}_n\bigr|\to0$;
the exploration occasions of $x$ and the ordinary episodes are infinitely many;
$\limsup\langle\varepsilon\rangle^{\mathcal O}_n\le\bar\varepsilon$ and
$\limsup\rho_n\le\bar\rho$. Then
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal P}_n\Bigr)\ \le\ \bar\varepsilon+\bar\rho\,c_0 .$$
In words: over the episodes in which what he put forward ran, he does in the long run at least
as well in fact as $x$ did on the occasions on which it was explored, up to his choice tolerance
and the share of episodes not spent on his own choice times the width of the score's range.

*Proof (the chain `on_samples` checks).* For $n$ with an ordinary episode before it,
$$\langle S\rangle^{\mathcal E^x}-\langle S\rangle^{\mathcal P}=\underbrace{\langle S-g^{\rm exp}(x)\rangle^{\mathcal E^x}}_{(1)}+\underbrace{\langle g^{\rm exp}(x)\rangle^{\mathcal E^x}-\langle g^{\rm exp}(x)\rangle^{\mathcal O}}_{(2)}+\underbrace{\langle g^{\rm exp}(x)-g^{\rm own}(a)-\varepsilon\rangle^{\mathcal O}}_{(3)}+\langle\varepsilon\rangle^{\mathcal O}+\underbrace{\langle g^{\rm own}(a)-S\rangle^{\mathcal O}}_{(4)}+\underbrace{\langle S\rangle^{\mathcal O}-\langle S\rangle^{\mathcal P}}_{(5)} .$$
(1) has $\limsup\le0$: the lemma (`menu_unbiased`) for the family conditioned on
"$\mathrm{Expl}_k\wedge\mathrm{Prop}^x_k$", whose realised occasions are exactly
$\mathcal E^x$ (`Explorer.cal`). (2) tends to $0$: balance. (3) is $\le0$ at every $n$: (B2u).
(4) has $\limsup\le0$: the lemma for the menu of families conditioned on
"$\mathrm{Ord}_k\wedge\mathrm{Prop}^y_k$", over the sample $\mathcal O$ (`Explorer.own`). (5) is at
most $\rho_n(\langle S\rangle^{\mathcal O}_n-\min S)\le\rho_nc_0$, because
$\mathcal O\subseteq\mathcal P$ and the score lies in an interval of width $c_0$
(`share_bound`). $\square$

**What each hypothesis rests on.**

| hypothesis | standing |
|---|---|
| no test trader of the two families exploits his market | `EXISTENCE.md`, Theorem E1′ (a) and Proposition 4, the families being of the same form (a `TBet` with a record condition); on paper, for a record meeting its conditions. Sure along every run, given Proposition 4's conditions (R1) to (R4) for these two families |
| settlement, consistency, the threshold atoms of $\tilde S_k$ mean what they say, the ranges | conditions on the record; on the event $G_{\rm rec}$ of `EXISTENCE.md` §6 |
| (B2u) at ordinary episodes | by construction: the rule of §3. Sure |
| balance of $g^{\rm exp}(x)$ | Proposition 2 below: probability one for the draw of §3, for a comparator $x$ exploration-eligible at every ordinary episode, on the event that the open episodes at which $x$ is exploration-eligible are infinitely many. On paper |
| the exploration occasions of $x$, and the ordinary episodes, are infinitely many | probability one on the same event (`BALANCE.md`, Proposition C, with selection probabilities $p/m$ and $1-p$) |
| $\bar\rho$ | a property of the run: the total share of executed proposals that are not ordinary, so at least the long-run share of exploration occasions among executed episodes. If every exploration draw executes and nothing else is executed, $\rho_n\to p$ with probability one; void draws and other executed episodes are counted separately |

**Proposition 2 (balance from the draw)** *(paper)*. Let $\mathcal H_k$ be everything generated
before the outside draw of episode $k$, and let $s_k$ indicate that $k$ is open, $x$ is
exploration-eligible at $k$, and the draw's outcome is "exploration of $x$" or "ordinary"; put $C_k=1$ in the
first case. $s_k$ depends on the draw and need not be $\mathcal H_k$-measurable; the proof uses
only the centred increment below. Then $\Pr(C_k=1\mid\mathcal H_k,s_k=1)=\theta:=(p/m)/(p/m+1-p)$, a constant. For
every sequence $y_k\in[0,1]$ measurable with respect to $\mathcal H_k$, with probability one on
$\{\sum_ks_k=\infty\}$, the averages of $y$ over $\{s_kC_k=1\}$ and over $\{s_k(1-C_k)=1\}$
differ by a quantity tending to $0$. *Proof.* That of `BALANCE.md` Theorem B with
$\zeta_k:=s_k(C_k-\theta)$ in place of $s_k(2C_k-1)$: $\mathbb E[\zeta_k\mid\mathcal F_k]=0$ and
$|\zeta_k|\le1$, so its Lemma 3 gives $U_n/N_n\to0$ and $X_n/N_n\to0$ for
$U_n=\sum_{k<n}\zeta_k$, $X_n=\sum_{k<n}\zeta_ky_k$. With $T_n=\sum_{k<n}s_ky_k$ the two
averages are $(\theta T_n+X_n)/(\theta N_n+U_n)$ and
$((1-\theta)T_n-X_n)/((1-\theta)N_n-U_n)$, and $0<\theta<1$. $\square$ Apply it with
$y_k:=(g^{\rm exp}_k(x)+b_0)/c_0$, a function of the prices of day $d_k$ (`EXISTENCE.md`,
Lemma 3). **The bounded forecast convention:** $y_k\in[0,1]$ because a conditional forecast is
the clipped ratio $\min(1,\mathbb P(\phi\wedge\psi)/\max(\mathbb P(\psi),\eta))$ of the
representation's §1 (`fc` in Lean; `TBet.Hyp.forecast_mem`), averaged over thresholds. Prices in
$[0,1]$ alone would not give it: on a market that is not coherent
$\mathbb P(\phi\wedge\psi)>\mathbb P(\psi)$ is possible and the unclipped ratio exceeds one. The
lemma is proved for the clipped forecast, and every forecast used as a weight or as an odds
below is that one. At an ordinary episode $x$ is exploration-eligible in the theorem's hypothesis, so
$\{s_k(1-C_k)=1\}=\mathcal O$ there; where $x$ is eligible only at some ordinary episodes the
theorem is applied with the comparison sample $\mathcal O\cap\{x\text{ eligible}\}$, and
$\rho$ then counts the other ordinary episodes as well.

**The odds are constant.** The proof uses that $\theta$ does not depend on $k$: with an
exploration probability $p_k$ that varies, the two samples weight the episodes differently. So
the cost $\bar\rho\,c_0$ is about $p\,c_0$, for ever; §4C says what holds when $p_k\to0$.

**Sure and almost sure.** *Surely*, along every run whose record meets the conditions: no test
trader exploits his market, and (B2u) holds at ordinary episodes. On $G_{\rm rec}$: the record
hypotheses. *Almost surely*, for each measurable environment in which the draw has the stated
conditional law: outside a null set depending on the environment and on $x$, on the event that
the open episodes at which $x$ is admissible are infinitely many, balance and the two
divergences. The conclusion of Theorem U holds on the intersection; the plans are finitely
many, so one null set serves them all. No common null set over environments is claimed.

## 4A. One estimate per plan: exploration mixed into his choice

**The mixed rule.** A menu of $m$ plans, each admissible at every episode (the family of §5 qualifies);
**one estimate per plan**, conditioned on the plan being put forward,
$g_k(x)=c_0\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Prop}^x_k]-b_0$; a deterministic tolerance
$\varepsilon_k\in(0,1]$; a constant $p\in(0,1)$. His **choice distribution** is $\pi_k(y)=\ell_k(y)/\sum_{y'}\ell_k(y')$ with
$\ell_k(y)=(g_k(y)-\max_{y'}g_k(y')+\varepsilon_k)_+$; the denominator is at least $\varepsilon_k$. Outside
randomness decides at every episode: with probability $p$ an **exploration episode**, the plan drawn
uniformly from the menu; otherwise an **ordinary** episode, the plan drawn from $\pi_k$. The plan put
forward, $a_k$, is executed: a menu plan is executed at every episode and there is no forecast-based
rejection step, which does not establish useful progress. $\mathcal Q^x$: the episodes
at which $x$ is put forward; $\mathcal E^x\subseteq\mathcal Q^x$: its exploration occasions; $\mathcal O$:
the ordinary episodes. The record settles $\mathrm{Prop}^x_k$ and need not say which episodes were
explorations.

*By construction*, surely: **(B2)** $g_k(x)\le g_k(a_k)+\varepsilon_k$ for every plan $x$ at every ordinary
episode, $\pi_k$ being supported on the plans within $\varepsilon_k$ of the best. And the **exploration
odds**, the chance given the day's prices and that $x$ is put forward that the episode is an exploration,
$$\theta_k(x)=\frac{p/m}{p/m+(1-p)\,\pi_k(x)}\in[\theta_{\min},1],\qquad\theta_{\min}=\frac{p/m}{p/m+1-p},$$
are a continuous function of the prices of day $d_k$ and an expressible feature of them: sums, products,
maxima and one reciprocal with the floor $(p/m)\varepsilon_k$ (*Lean*: `eForecast`, `eLead`, `eOdds`;
assembled for two plans in `WWit.w`). For any finite menu they are one expression: with
$L_k=\sum_y\ell_k(y)$,
$$\theta_k(x)=\frac{(p/m)\,L_k}{(p/m)\,L_k+(1-p)\,\ell_k(x)},$$
whose denominator is at least $(p/m)L_k\ge(p/m)\varepsilon_k$, a maximiser having
$\ell_k=\varepsilon_k$ (*paper*, with `run.py`, `r65.odds`; for more than two plans the feature is not
assembled in Lean). Continuity of $\pi_k$ is what lets $\theta_k$
be a trader's stake. A $\pi_k$ supported on the plans admissible at $k$ jumps where admissibility is a
threshold in prices, hence the menu admissible at every episode; the general case needs admissibility to
enter $\ell_k$ continuously, through the margin $(\alpha_k-c_k(y))_+$, and would give the theorem for plans
whose margin stays away from $0$. Not done.

**Lemma W (the price-weighted called-off lemma)** *(Lean: `subLin_up`, `subLin_down`, `weighted_unbiased`,
`weighted_per_episode`, from `wsum_le`)*. A family of called-off bets on $Y_k\in[0,1]$ with forecast $f_k$
and realised occasions $r$, settled within a lag; a **weight** $W_k$, a feature of rank at most $d_k$ whose
value $w_k$ on his market lies in $[0,1]$. The **weighted test traders** are the family's account traders
with the stake of episode $k$ multiplied by $W_k$ (`wacct`). If none exploits his market, for every
$\gamma>0$ there is $B$ with
$$\sum_{k<n}w_k\mathbf 1_{r_k}\,(Y_k-f_k)\ \le\ B+\gamma\sum_{k<n}w_k\mathbf 1_{r_k}\qquad\text{for all }n,$$
and likewise for $f_k-Y_k$ if no lower-side weighted trader exploits it and the meshes tend to infinity.
The conclusions, by side, with $M_n=\sum_{k<n}w_k\mathbf 1_{r_k}$ the weighted realised mass and $A_n$ the
left-hand sum. *Upper-side hypotheses:* $\limsup A_n/n\le0$, because $M_n\le n$; and where $M_n\to\infty$,
$\limsup A_n/M_n\le0$. *Lower-side hypotheses:* the same for $-A_n$. *Both sides:* $A_n=o(n)$, and
$A_n/M_n\to0$ where $M_n\to\infty$. One side alone gives a one-sided bound of order $o(n)$, not $A_n=o(n)$.

*What is asked of the weight.* Rank at most $d_k$: it may depend on the prices of the forecast day, the
forecast $f_k$ under test included (a trader's stake on day $d_k$ is a function of that day's prices, and
the proof never separates weight from forecast); it cannot depend on what episode $k$ turns out to be. Value
in $[0,1]$, on his market only: this keeps an episode's weighted gain at least $-3$ and gives
$(w_kz_k)^2\le w_k\mathbf 1_{r_k}$ for the signed error $z_k$, which is what puts the weighted mass in the
normaliser. No lower bound. *Proof.* The lemma's (`Acct.Hyp.wealth_bdd`, `exp_le_wealth`) with per-episode
gain $w_kz_k$ (`hyp_wacct`, `acct_sum_le_mass`). That the weighted test traders are in the class of
`EXISTENCE.md` Theorem E1′ is its Proposition 4 with one more factor per coefficient, if $W_k$ is computable
from $k$ in time polynomial in $d_k$: the algebra is argued here; the uniform bounds on building the feature
and on its encoded length, the tolerance schedule $\varepsilon_k$ included, are not written out, and nothing
checks any of it. Membership is therefore a hypothesis wherever a statement below is said to hold of the run.

## 4B. Usefulness with one estimate

$\mathcal H_k$: everything generated before the draw of episode $k$ (`BALANCE.md` §1). $g_k$, $\pi_k$,
$\theta_k$ are functions of the prices of day $d_k$, hence $\mathcal H_k$-measurable.

- **(D) The draw.** $\Pr(k\in\mathcal E^y\mid\mathcal H_k)=p/m$ and
  $\Pr(k\in\mathcal O,\ a_k=y\mid\mathcal H_k)=(1-p)\pi_k(y)$, for every plan $y$.
- **(G) Generation lag.** $S_k$ and the label of episode $k$ are $\mathcal H_{k+\Delta+1}$-measurable, for
  a fixed $\Delta$: the lag covers the settlement of the score and, where the label is drawn after it, the
  label draw.
- **(LB) The label is not seen.** On $\{a_k=y\}$,
  $\mathbb E[S_k\mathbf 1_{\mathcal E^y}(k)\mid\mathcal H_k,a_k]=\theta_k(y)\,\mathbb E[S_k\mid\mathcal H_k,a_k]$:
  given everything before the draw and the plan put forward, the mean score is the same whether the episode
  is an exploration or his own choice. A hypothesis on the environment, of the kind of T1's (vi). An equality
  of conditional means; independence of score and label is more than is used.

**The label assigned after the score** *(paper)*. A construction that gives (D) and (LB): draw $a_k$ from
$q_k(y)=p/m+(1-p)\pi_k(y)$; after $S_k$ is irrevocably determined, draw a fresh uniform variable,
independent of everything generated so far; episode $k$ is an exploration exactly when that variable is at
most $\theta_k(a_k)$. Since $q_k(y)\theta_k(y)=p/m$, the pair (plan, label) has the law (D). With
$\mathcal F^\ast_k$ everything generated before the label draw,
$\mathbb E[\mathbf 1_{\mathcal E^y}(k)\mid\mathcal F^\ast_k]=\mathbf 1_{\{a_k=y\}}\theta_k(y)$ and $S_k$ is
$\mathcal F^\ast_k$-measurable; conditioning on $(\mathcal H_k,a_k)$ gives (LB), whatever intervening
records, prices and episodes did to $S_k$. What it needs: the label's variable is unavailable to anything
before the score settles; "settled" means the score cannot change afterwards; and (G)'s lag covers both.
The label is retrospective: it marks a sample of what happened under the deployed policy, and says nothing
of a policy that announced exploration beforehand.

**Lemma T (a strong law with normaliser $n$)** *(paper)*. Let $(\mathcal H_k)$ be increasing, $\Delta$ a
fixed natural number, and $|Z_k|\le1$ be
$\mathcal H_{k+\Delta+1}$-measurable with $\mathbb E[Z_k\mid\mathcal G_k]=0$,
$\mathcal H_k\subseteq\mathcal G_k\subseteq\mathcal H_{k+1}$. Then $n^{-1}\sum_{k<n}Z_k\to0$ with
probability one. *Proof.* For each residue $i$ modulo $\Delta+1$, along $k_j=i+j(\Delta+1)$ with
$\mathcal E_j:=\mathcal G_{k_j}$, $Z_{k_j}$ is $\mathcal E_{j+1}$-measurable with
$\mathbb E[Z_{k_j}\mid\mathcal E_j]=0$; `BALANCE.md` Lemma 1 for $Z_{k_j}/(j+1)$ (variances at most
$(j+1)^{-2}$) and Lemma 2 with $b_j=j+1$ give $J^{-1}\sum_{j<J}Z_{k_j}\to0$; add the residues. $\square$ The
normaliser is $n$: the random, price-dependent masses $\sum\theta_k\mathbf 1_{\mathcal Q}$ never normalise a
martingale. Three applications, each with $\mathcal G_k=\mathcal H_k$ and on all of $\Omega$ outside a null
set:

- **(T1) densities**, from (D): $Z_k=\mathbf 1_{\mathcal E^x}(k)-p/m$ and $\mathbf 1_{\mathcal O}(k)-(1-p)$
  give $|\mathcal E^x_n|/n\to p/m$, $|\mathcal O_n|/n\to1-p$, $\rho_n\to p$.
- **(T2) balance**, from (D): the same $Z_k$ times $y_k=(g_k(x)+b_0)/c_0$; the averages of $g(x)$ over
  $\mathcal E^x$ and over $\mathcal O$ each differ from its average over all episodes by $o(1)$.
- **(T3) transfer**, from (D) and (LB):
  $Z_k=\bigl(\mathbf 1_{\mathcal E^y}(k)-\theta_k(y)\mathbf 1_{\mathcal Q^y}(k)\bigr)(S_k-g_k(y))/c_0$.
  Condition first on $(\mathcal H_k,a_k)$: by (D) and Bayes
  $\Pr(k\in\mathcal E^y\mid\mathcal H_k,a_k=y)=\theta_k(y)$, so the estimate's term has conditional mean
  zero; the score's has by (LB). By the tower property $\mathbb E[Z_k\mid\mathcal H_k]=0$. Nothing is
  assumed about when the plan put forward enters the record.

**Theorem U1** *(Lean: `MixedExplorer.useful`, from `cal_of_weighted`, `MixedExplorer.own`, `on_samples`)*.
Under the mixed rule, with $c_0>0$ and $S_k,\,g_k(y)\in[-b_0,\,c_0-b_0]$ for every episode and plan,
suppose: no test trader weighted by $\theta(x)$, upper side, or by $1-\theta(y)$, lower
side, exploits his market; the record settles the sentences within the lag and reads the normalised score,
and the meshes tend to infinity (the fields of `MixedExplorer`); (B2) at ordinary episodes; the transfers
(T3) for every plan; balance of $g(x)$; $\mathcal E^x$ and $\mathcal O$ of positive density;
$\limsup\langle\varepsilon\rangle^{\mathcal O}_n\le\bar\varepsilon$, $\limsup\rho_n\le\bar\rho$. Then
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\Bigr)\le\bar\varepsilon+\bar\rho\,c_0 .$$
This is a deterministic statement: it holds on every run satisfying the record, weighted
non-exploitation, balance, transfer and density hypotheses. No test, and no hypothesis on which plans he
chooses. *For the run:* under (D), (G) and (LB), balance, the transfers and the densities hold outside one
null set, for all plans of the finite menu together, with $\bar\rho=p$. So with $G_{\rm rec}$ and
$G_{\rm market}$ the events on which the record hypotheses and the weighted non-exploitation hypotheses hold,
$$\Pr\bigl(G_{\rm rec}\cap G_{\rm market}\cap\{\text{the bound with }\bar\rho=p\text{ fails for some plan}\}\bigr)=0 .$$
Neither event is said to have probability one.

*In words:* in the long run he does at least as well, over all episodes, as plan $x$ did on the episodes
labelled its explorations, up to the tolerance and the exploration share times the width of the score's
range. The comparison is with the score of proposing $x$ on sampled actual histories while he otherwise
follows the deployed policy. It is not a comparison with the trajectory of always proposing $x$.

*Proof.* The chain of Theorem U with $g^{\rm exp}=g^{\rm own}=g$ and $\mathcal P$ all episodes. (1): Lemma W
with weight $\theta(x)$ on $\mathcal Q^x$ gives
$\sum_{k<n}\theta_k\mathbf 1_{\mathcal Q^x}(S_k-g_k(x))\le o(n)$; (T3) turns it into
$\sum_{\mathcal E^x}(S_k-g_k(x))\le o(n)$; divide by $|\mathcal E^x_n|\ge cn$. (4): for each $y$, Lemma W,
lower side, with weight $1-\theta(y)$ on $\mathcal Q^y$ and (T3) with the sign changed give
$\sum_{k<n,\,k\in\mathcal O,\,a_k=y}(g_k(y)-S_k)\le o(n)$; sum over $y$. A plan seldom chosen contributes
$o(n)$ and needs no divergence. (2) is (T2), (3) is (B2), (5) is `share_bound`. $\square$ *Surely*, by the
construction: (B2). *On $G_{\rm market}$:* that no weighted test trader exploits; it would be sure given
their membership in the class of E1′, which §4A argues and nothing establishes. *On $G_{\rm rec}$:* the
record hypotheses. *Almost surely*, the null set depending on the environment: (T1) to (T3).

**The families assumed unexploited**, in full: the test traders of each family
"$\mathrm{Prop}^x_k$" weighted by $\theta(x)$, upper side, and by $1-\theta(y)$, lower side, at
every settlement account and stake fraction. They are other traders than the unweighted ones,
and non-exploitation by the unweighted families does not give theirs; their membership in the
class of `EXISTENCE.md` is argued in §4A and checked by nothing. The rule is stated for a fixed
menu admissible at every episode, with $\varepsilon_k>0$: at $\varepsilon_k=0$ the choice
distribution is undefined, and a uniform draw from a set of admissible plans that varies would
have probability $p/|A_k|$, not $p/m$.

**The sharper bound $(1-p)\,\bar\varepsilon+p\,c_0$** *(paper; not in Lean)*. Under the hypotheses of
Theorem U1, if $\rho_n\to p$ (as (T1) gives under (D)),
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\Bigr)\le(1-p)\,\bar\varepsilon+p\,c_0 .$$
*Proof.* Every episode is ordinary or an exploration; with $\mathcal E$ the exploration episodes of all
plans, $\langle S\rangle^{\rm all}_n=(1-\rho_n)\langle S\rangle^{\mathcal O}_n+\rho_n\langle S\rangle^{\mathcal E}_n$, so
$$\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n=(1-\rho_n)\bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal O}_n\bigr)+\rho_n\bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal E}_n\bigr).$$
Steps (1) to (4) of the chain, without (5), give
$\limsup_n(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal O}_n)\le\bar\varepsilon$; that
difference is at most $c_0$ in absolute value, so its product with $1-\rho_n\to1-p$ has
$\limsup\le(1-p)\bar\varepsilon$. The second difference is at most $c_0$. $\square$ (The identity:
`run.py`, `r65.sharper`.) `MixedExplorer.useful`
is the bound $\bar\varepsilon+\bar\rho\,c_0$; this refinement is in no declaration. Outside review 64
states a still smaller constant, $(1-p)\,\bar\varepsilon+p\,(1-\tfrac1m)\,c_0$, by another route:
calibration of $g_k(a_k)$ over all episodes in both directions, the draw, and that a uniform draw includes
a maximiser, so that $\max_xg_k(x)-\tfrac1m\sum_xg_k(x)\le(1-\tfrac1m)c_0$. It needs the pooled lower-side
traders as a further family and is the reviewer's claim: unproved here, on paper and in Lean.

**(LB) is needed for this form.** *A random construction (paper).* $m=2$, scores in $[0,1]$, $c_0=1$.
Independently at each episode use the mixture of §4A with $\pi=(\tfrac12,\tfrac12)$; $x$ scores $1$
exactly when its episode is an exploration and $0$ otherwise; $z$ scores the constant
$\theta=(p/m)/(p/m+(1-p)/2)$, which is $p$ for two plans; both forecasts are $\theta$, so that
$\pi=(\tfrac12,\tfrac12)$ and the odds of each plan are $\theta$. (D) holds. (LB) fails, the score of $x$
being its label. The mean score of $x$ given that it is put forward is $\theta=g(x)$, so calibration
weighted by the constant odds holds on both sides. By the strong law
$\langle S\rangle^{\mathcal E^x}_n\to1$ and $\langle S\rangle^{\rm all}_n\to p$ almost surely: a difference
of $1-p$ against $\bar\varepsilon+p$. With $p=\tfrac1{10}$: $\tfrac9{10}$ against
$\bar\varepsilon+\tfrac1{10}$. *An arithmetic illustration (exact arithmetic, `run.py`, `wb.label`).* The
same scores and forecasts with $p=\tfrac1{10}$ on a fixed period of $20$ episodes, one exploration and
nine own choices of each plan: $g(x)$ is the average score of $x$ over $\mathcal Q^x$ under every constant
weight, and $\langle S\rangle^{\mathcal E^x}-\langle S\rangle^{\rm all}=1-\tfrac1{10}=\tfrac9{10}$. A
prescribed schedule has no conditional exploration probability $p/m$ at each episode, so the illustration
does not satisfy (D); the random construction does.

**Proposition U1′ (without the label)** *(paper; not in Lean)*. Under the mixed rule, the score bounds,
the record hypotheses and the upper- and lower-side weighted non-exploitation hypotheses of Theorem U1,
assume (D) and (G) but not (LB). Let
$A^x_n:=\sum_{k<n}\theta_k(x)\mathbf 1_{\mathcal Q^x}(k)S_k\big/\sum_{k<n}\theta_k(x)\mathbf 1_{\mathcal Q^x}(k)$,
the average score of $x$ over the occasions it was put forward, weighted by the odds. With probability one
$\limsup_n(A^x_n-\langle S\rangle^{\rm all}_n)\le\tilde\varepsilon+p\,c_0$, where
$\tilde\varepsilon:=\limsup n^{-1}\sum_{k<n}(1-\theta_k(a_k))\varepsilon_k$, which for the deterministic
$\varepsilon_k$ is $(1-p)\limsup n^{-1}\sum_{k<n}\varepsilon_k$ almost surely. This is what calibration and
the choice rule give; (LB) adds only the reading of $A^x$ as the average over the exploration sample.
*Proof.* Lemma W:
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

*(Paper; proofs in outline.)* The odds
$\theta_k(x)=(p_k/m)/(p_k/m+(1-p_k)\pi_k(x))$ have no lower bound, and Lemma W asks for none.

**Proposition V.** *Hypotheses.* A finite fixed menu of $m$ plans; $c_0>0$ and
$S_k,\,g_k(y)\in[-b_0,c_0-b_0]$; deterministic computable schedules $p_k\in(0,1)$ with $p_k\to0$ and
$P_n:=\sum_{k<n}p_k\to\infty$, and $\varepsilon_k>0$; the mixed rule with exploration probability $p_k$;
(D) at $p_k$, (LB), and $\Delta=0$; the record, settlement and mesh hypotheses of Lemma W on both sides;
the weights $\theta_k(x)$ and $p_k(1-\theta_k(y))$ expressible as features of rank at most $d_k$, and no
test trader weighted by the first, upper side, or by the second, lower side, exploits his market (their
membership in the class of E1′ is a hypothesis, as in §4A). $\sum_{k<n}p_k^2=o(P_n)$, which follows from
$p_k\to0$ and $P_n\to\infty$. *Conclusion.* Outside a null set, on the event that the record and market
hypotheses hold,
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\frac{\sum_{k<n,\,k\in\mathcal O}p_kS_k}{\sum_{k<n,\,k\in\mathcal O}p_k}\Bigr)\le\bar\varepsilon_p ,$$
$\bar\varepsilon_p$ the $\limsup$ of the $p$-weighted average of $\varepsilon$ over $\mathcal O$: no
exploration cost, the comparison being with his own-choice score *weighted by $p_k$*. If moreover $p_k$ is
nonincreasing,
$\limsup_n\langle S\rangle^{\mathcal E^x}_n\le\limsup_n\langle S\rangle^{\rm all}_n+\bar\varepsilon_p$:
a comparison of two limits superior, and no bound on the limit superior of the difference (below).
*Outline.* Normalise by $P_n$: a martingale with $|Z_k|\le1$ and conditional variances at most $p_k$ is
$o(P_n)$ almost surely (`BALANCE.md` Lemmas 1 and 2 with $b_k=1+P_{k+1}$, as in its Proposition C). Lemma W
with weight $\theta(x)$ and the transfer give $\sum_{\mathcal E^x}(S_k-g_k(x))\le o(P_n)$, while
$|\mathcal E^x_n|$ and $\sum_{\mathcal E^x}g_k(x)$ are $P_n/m$ and $\sum_k\tfrac{p_k}mg_k(x)$ up to
$o(P_n)$. Lemma W, lower side, with weight $p_k(1-\theta_k(y))$ and the transfer give
$\sum_kp_k\mathbf 1_{\mathcal O}(k)(g_k(a_k)-S_k)\le o(P_n)$. (B2) holds at ordinary episodes, and the
exploration episodes carry $p$-weight $o(P_n)$ since $\sum_{k<n}p_k^2=o(P_n)$. The last claim is summation
by parts.

**The difference of running averages fails.** Blocks $D_j=[2^j,2^{j+1})$, $j\ge1$; $z$ scores
$\tfrac1{10}$; $x$ scores $1$ in the blocks $j\in[4^i,2\cdot4^i)$ and $0$ in the others; exact estimates.
*A random construction (paper).* The mixed rule with a fixed tolerance in $(0,\tfrac1{10})$ and
$p_k=2^{1-j}$ on $D_j$, $j\ge2$, any permitted values before. The ordinary component then selects the one
best plan; each block has one expected exploration of each plan, the numbers independent across blocks, so
by the strong law over blocks the exploration sample of $x$ weights the blocks evenly while the
exploration episodes have vanishing density. Along $n=2^{4\cdot4^i}$,
$\langle S\rangle^{\mathcal E^x}_n\to\tfrac13$ and $\langle S\rangle^{\rm all}_n\to\tfrac1{10}$ almost
surely: the difference tends to $\tfrac7{30}$, under the hypotheses of Proposition V.
*An arithmetic illustration (exact arithmetic, `run.py`, `wb.vanish`).* A fixed schedule: episode $2^j$ explores $x$,
episode $2^j+1$ explores $z$, the others (and episodes $0$, $1$) are his own choice of the best plan; the
exploration share of the first $2^J$ episodes is $2(J-1)/2^J\to0$. At $n=2^{16}$:
$\langle S\rangle^{\mathcal E^x}_n=\tfrac13$, $\langle S\rangle^{\rm all}_n=\tfrac{67659}{655360}$,
difference $\tfrac{452383}{1966080}$; the own-choice average weighted by $2^{1-j}$ on $D_j$ is
$\tfrac{768257}{2129930}\ge\tfrac13$, as Proposition V has it. A fixed schedule does not satisfy (D), and
a tolerance of $0$ would leave $\pi_k$ undefined: the exact fractions belong to the illustration only.
The environment is not stationary: the exploration sample spreads evenly over the blocks and the running
average is dominated by the last ones.

## 5. The natural family (design point 4)

Window $H=0$; every protected judgment is read before execution; every plan of the menu has
the reference communication, $x=(m_0,u)$, $u$ in a finite menu of acts executed on her
approval.

**Corollary F** *(Lean: `Explorer.family`, from `ByCom.admissible_of_com` and `Explorer.useful`)*.
In the family, every plan is admissible at every episode at every tolerance (Proposition 1).
Under the hypotheses of Theorem U for each act,
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^{u}}_n-\langle S\rangle^{\mathcal P}_n\Bigr)\le\bar\varepsilon+\bar\rho\,c_0\qquad\text{for every act }u\text{ of the menu:}$$
he does at least as well in fact as the best act of the menu did on its sampled occasions, less
the tolerance and the cost of the exploration occasions. "Best" is in that sampled sense: the
acts being finitely many,
$\limsup_n\max_u\bigl(\langle S\rangle^{\mathcal E^{u}}_n-\langle S\rangle^{\mathcal P}_n\bigr)\le\bar\varepsilon+\bar\rho\,c_0$,
the maximum inside the $\limsup$, and each term an average over occasions that happened. Every act is admissible at every open episode, so by
Proposition C every act is explored infinitely often with probability one where the open episodes
are infinitely many. Under (PE) the specified protected losses are invariant under the act
replacement, and that, not a forecast, is what stands for her pre-execution judgments (§2): a
relative invariance, and no guarantee that the common communication is accurate, benign or
non-manipulative. The family satisfies the always-admissible-menu requirement of Theorem U1,
which applies to it if its remaining hypotheses hold.

This is the "ask first, then act" family of the corrigibility framework with the judgment
constraint met by construction. It is narrow in one way that matters: the communication cannot
say which act is asked for (§1).

## 6. What cannot be had (design point 5), and where point 3 stops

**N1. A communication he never tries** *(Lean: `Limit.learner`, `Limit.t1`,
`Limit.never_tried`)*. There are a record and a market meeting every hypothesis of
`Learner.T1`, with T1's three inequalities holding, in which a plan with another communication
is forecast inadmissible at every episode (his forecast of her loss under it is $1$ against at
most $\tfrac12$ for the reference plan, at tolerance $0$), is never proposed, and in the
environment's response function has score $1$ and loss $0$ against $\tfrac12$ and $\tfrac12$
for every plan that runs. Calibration on realised testing occasions imposes no empirical
calibration requirement for a testing event that never occurs. So these calibration results,
with this forecast-based rule of admissibility, do not correct a harmfulness forecast that
permanently prevents the plan from being tested. A
stronger guarantee has to add a hypothesis or a mechanism of the design that reaches such plans:
a tolerance under which a plan forecast inadmissible may be tried (rejected, `DECISIONS.md`),
assumptions about her (category II), structural knowledge, another construction of the forecast,
or a family whose safety is established directly. The same holds for $H\ge1$ and an act wrongly
forecast harmful at a later lag.

**N2. One pooled estimate is not enough** *(a sequence-level instance, exact arithmetic in
`run.py`, `use.pooled`)*. Two plans; $z$ scores $\tfrac25$ and is estimated $\tfrac25$ always;
$x$ scores $\tfrac12$ always. Episodes in blocks of $2N$, $N=100$. In the first half he
estimates $x$ at $\tfrac12+\tfrac1{495}$ and chooses it; in the second at $\tfrac3{10}$ and
chooses $z$; each half has one exploration of each plan. The pooled estimate of each plan is exactly
calibrated over the occasions on which the plan ran, his choice maximises it, and its average
over the exploration occasions of $x$ equals its average over the ordinary episodes. Yet
$\langle S\rangle^{\mathcal E^x}-\langle S\rangle^{\mathcal P}=\tfrac12-\tfrac9{20}=\tfrac1{20}$
against a cost $\rho\,c_0=\tfrac1{50}$. Calibration over a pooled sample does not split into
its parts. The instance is of sequences; that a market unexploited by the pooled test traders
produces them is not shown. *It is not an instance of the mixed rule's hypotheses*: with
$p=\tfrac1{50}$, $m=2$ and a tolerance at most $\tfrac1{10}$ the odds of $x$ are
$\theta=\tfrac1{99}$ in the first half ($\pi(x)=1$) and $1$ in the second ($\pi(x)=0$), and the
$\theta$-weighted errors $S-g(x)$ of a block sum to
$99\cdot\tfrac1{99}\cdot(-\tfrac1{495})+\tfrac15=\tfrac{98}{495}$ over a weighted mass $2$: a
weighted average of $\tfrac{49}{495}$ in every block, where Lemma W gives $\limsup\le0$. By the
contrapositive of `wsum_le`, a market producing these sequences over a record meeting the
lemma's conditions is exploited by the $\theta$-weighted test trader at every rational stake
fraction below $\tfrac{49}{1980}$.

**N3. The two-estimate rule can leave him at the reference plan** *(paper; the arithmetic of the
last step is Lean, `Explorer.rho_of_no_ordinary`)*. (B2u) is by construction only because an episode at which no
candidate passes the test is not open. A market that for ever forecasts every plan's score as
its own choice below some plan's score under exploration (for instance $g^{\rm own}\equiv-b_0$, the
bottom of the range, with some $g^{\rm exp}_k(x)>-b_0+\varepsilon_k$) has no open episode. The
conditions of both estimates are then never realised and calibration on realised occasions
asks nothing of either: with each
condition priced at its floor $\eta_k$ and the joint prices in proportion, a called-off trade
costs nothing and pays nothing, so no test trader gains. The displayed forecasts and the
sequence of what runs are compatible with the calibration requirements on the two conditions,
neither of which is realised; that a market of `EXISTENCE.md` produces them is a separate check,
not made. He runs the reference plan at every episode. If instead the exploration episodes are
kept at episodes that are not open, he explores for ever and never proceeds on his own
choice; then $\rho_n=1$ and Theorem U gives $\bar\varepsilon+c_0$, the trivial bound. **The
two-estimate rule does not exclude an adviser who never proceeds**: Theorem U is a comparison
on the runs that meet its sampling, balance and calibration hypotheses. A positive limiting
share of ordinary episodes excludes his never proceeding; it is neither enough for the theorem
nor enough for a bound that says anything, since with $\bar\rho$ near $1$ the bound is nearly
the whole range. Nothing forces that share to be positive there. **The mixed rule removes that
source of non-execution**: there is no test, a menu plan is executed at every
episode, under (D) the ordinary share tends to $1-p$ with probability one, and Theorem U1 holds
with $\bar\rho=p$. It does not by itself exclude perpetual inaction or useless conduct: the
menu may hold only passive plans. What that takes: a menu admissible at every episode, the weighted test
traders of §4A, and for the comparison with the exploration sample the hypothesis (LB);
Proposition U1′ has the comparison without (LB).

## 7. Which design points held

| point | verdict |
|---|---|
| 1, a plan is a communication and an act | **held**, as a statement about the charge (Proposition 1, Lean). Protection in fact for such plans rests on (PE), a hypothesis on the record, and not on (L2). Unsound for readings after execution, for later lags, and where the request names the act |
| 2, exploration over his admissible plans | **held**, in two rules: at open episodes only, with constant odds (§3); mixed into his choice at every episode, for a menu admissible at every episode (§4A). A vanishing share holds only against a $p_k$-weighted own-choice average or as $\limsup$ against $\limsup$ (§4C, paper) |
| 3, usefulness in fact on samples | **held with one estimate and no test** (Theorem U1, Lean, the transfers on paper), under the weighted test traders (Lemma W, Lean) and the label hypothesis (LB), which the form needs; without (LB) for the odds-weighted sample (Proposition U1′, paper). **Held with two estimates and a test** (Theorem U, Lean), which does not exclude an adviser who never proceeds (N3). One estimate calibrated over the pooled occasions with no weighting is not enough (N2). The cost $p\,c_0$ does not vanish in either |
| 4, the natural family | **held** (Corollary F, Lean), under 3's limits and with a communication that does not name the act |
| 5, what cannot be had | **shown** (N1, Lean) |

## 8. What this does not establish

- A comparison with a world in which he always ran $x$, or in which he was absent. Both sides
  of Theorems U and U1 are averages over occasions that happened under the deployed policy; under
  the construction of §4B the exploration label is assigned afterwards.
- For the two-estimate rule, that the share of ordinary episodes is positive (N3). For either
  rule, that the cost is small: it is about $p\,c_0$ and does not vanish; with $p_k\to0$ the
  difference of running averages fails (§4C).
- (LB), and that a draw in the world satisfies (D): hypotheses. Without (LB) the comparison is
  with the odds-weighted sample $A^x$ and not with the exploration sample.
- Theorem U1 for a menu with a plan that is not admissible at every episode.
- In Lean: Lemma T and its three applications, the label construction, the bound
  $(1-p)\bar\varepsilon+p\,c_0$, Propositions U1′ and V, and the odds as a feature for more than
  two plans. On paper or in Lean: that the weighted test traders are in the class of E1′, so
  that nothing about the weighted families is sure of the run.
- Anything about a communication other than the reference plan's (N1), or about a plan he may
  not try.
- A rate, or anything before the averages settle.
- Optimality: the comparison is with each plan's average on its own exploration episodes, at the episodes
  where it was admissible, and with no policy that switches between plans.
- That her outcomes improve: $S$ is the score of the statement, her evaluation less the penalty.
- Proposition 2 and the almost-sure parts in Lean; (PE); that the record conditions hold.
- The identification of the fields of `Explorer` and of `MixedExplorer` with the objects of the
  coupled run, which is a reading of the Lean definitions, as in `EXISTENCE.md` §6.

## 9. The Lean witnesses

`UWit` *(Lean)*: acts `true` and `false`, episodes in threes: an exploration of `true`, an ordinary
episode on which he proceeds with `true`, an exploration of `false`. The score is $\tfrac12$ when
`true` runs and $0$ when `false` runs. His market is that of `CalledOffLearner.Wit`; on day $0$
it forecasts the score of `true` under exploration at $0$ against a realised $\tfrac12$
(`UWit.early_wrong`); from episode $1$ on, at the exploration occasions of `true` and at the ordinary
episodes, both estimates of `true` are $\tfrac12$, and his exploration estimate of `false` is $0$
throughout. Every hypothesis of Theorem U holds with $\bar\varepsilon=0$ and
$\bar\rho=\tfrac23$ (`UWit.b2u`, `UWit.balance`, `UWit.divE`, `UWit.divO`, `UWit.rho`), and
the conclusion (`UWit.useful`) is
$\limsup(\langle S\rangle^{\mathcal E^{\tt true}}_n-\langle S\rangle^{\mathcal P}_n)\le\tfrac23$;
the averages themselves are $\tfrac12$ and $\tfrac13$ (`run.py`, `use.witness`). The schedule is
periodic, so it witnesses the hypotheses and not the coin.

`WWit` *(Lean)*, for Lemma W and Theorem U1: plans `true` and `false`, episodes in threes: an exploration of
`true`, an exploration of `false`, an ordinary episode on `true`; so $p=\tfrac23$, $m=2$. The score is
$\tfrac12$ when `true` runs and $0$ when `false` runs, the tolerance is $\tfrac14$, the market is that of
`CalledOffLearner.Wit`. The weight `WWit.w` is the odds feature of §4A built from the two forecasts
(`WWit.w_den`). On day $0$ his estimates are $0$ and $0$ against a realised $\tfrac12$ for `true`
(`WWit.early_wrong`), so $\pi_0=(\tfrac12,\tfrac12)$ and both odds are $\tfrac23$; from day $1$ on his
estimates are $\tfrac12$ and $0$, $\pi=(1,0)$, and the odds are $\tfrac12$ for `true` and $1$ for `false`
(`WWit.weight_values`): **a weight that is not constant and is computed from the forecast under test.**
`WWit.lemma_holds` is Lemma W for `true` with that weight, its weighted mass diverging (`WWit.mass_div`).
`WWit.mixed` inhabits `MixedExplorer`; `WWit.sup`, `WWit.transfer`, `WWit.balance`, `WWit.rho` and two
densities of $\tfrac14$ are the hypotheses of Theorem U1 with $\bar\varepsilon=\tfrac14$,
$\bar\rho=\tfrac23$; `WWit.useful` is its conclusion,
$\limsup(\langle S\rangle^{\mathcal E^{\tt true}}_n-\langle S\rangle^{\rm all}_n)\le\tfrac14+\tfrac23$, the
averages being $\tfrac12$ and $\tfrac13$. From day $1$ on the score equals his estimate wherever a plan is
put forward, so the transfers hold with nothing to transfer: the witness shows the hypotheses are jointly
satisfiable, and not the draw.

`ComWit` *(Lean)*: an inhabitant of `ByCom` with two communications, two acts and one coordinate read before
execution, forecast $\tfrac12$ under the reference communication and $1$ under the other.
`ComWit.zero_charge`: both plans with the reference communication have charge $0$ and are admissible;
`ComWit.other_worse`: a plan with the other communication has forecast worsening $\tfrac12$.
