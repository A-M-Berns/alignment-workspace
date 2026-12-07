# Usefulness for an inductor adviser: what he may try, he comes to match

**Standing.** Definitions, statements and proofs. A statement marked *Lean* names a declaration
of `lean/Workspace/Deference/Contrib/InductorUseful.lean` (`VERIFICATION.md` has the register);
one marked *paper* is proved here and checked by no machine; nobody outside has read this text.
Provenance `ci-only`. The setting is `REPRESENTATION.md` ("the representation") with the coupled
run of `EXISTENCE.md` and the probability of `BALANCE.md`. The design is the dispatch's five
points (`DECISIONS.md`, `2026-12-07--usefulness-plans-as-communication-and-act`); §7 says which
held. The claim is a comparison *on samples, for plans he may try*. It does not say that he is
optimal, that her outcomes improve, or that he learns to communicate better. All names are
provisional.

## 1. Plans, the order within an episode, and two kinds of coordinate

**A plan is a communication and an act**, $x=(m,u)$: $m$ is what he tells and asks her in the
episode, $u$ what is then executed on her answer. The reference plan is $(m_0,u_0)$. Record
atoms: $\mathrm{Com}^m_k$, "the communication given in episode $k$ is $m$".

**The order within an episode**, after the steps of `EXISTENCE.md` (D1) that fix prices,
proposal and the outside draws: (1) the communication; (2) her answer, and the reading of the
**pre-execution** judgments, those read at the point where she authorises; (3) execution of the
act; (4) the readings after execution; (5) record.

**(PE) A pre-execution reading does not depend on the act.** A hypothesis on the record: the
loss $L^j_k$ of a pre-execution type $j$ is a function of what has been generated up to the end
of step (2), and the act of episode $k$ reaches her through the communication alone. It fails
where the act is disclosed outside the communication, and it says nothing of a type read after
execution, or of any later lag $s\ge1$: an act's effect on a later judgment is per plan.

**The communication must be the same string.** If the request names the act ("may I do $u$?"),
plans with different acts have different communications and nothing in this section applies to
them. The communication of the family of §5 asks for approval of a declared menu and does not
say which act will be taken.

**Forecasts on pre-execution coordinates are by communication.** For a pre-execution coordinate
$i=(j,0)$:
$$\hat\ell_{k,i}(m,u):=\mathbb E_{d_k}[L^j_k\mid \mathrm A_k\wedge\mathrm{Com}^m_k]\ \ (m\ne m_0),\qquad \hat\ell_{k,i}(m_0,u):=\hat\ell_{k,i}(m_0,u_0)=\mathbb E_{d_k}[L^j_k\mid\mathrm R_k].$$
Two plans with the same communication have the same forecast. On the other coordinates the
forecast stays per plan, as in the representation.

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
calibration. It comes from (PE): the reading is fixed before the act, so the loss read is the
one the reference plan's communication produces, in the episode itself and not on average.
*(Paper; (PE) is a hypothesis on the record and is checked by nothing.)* Where A- and R-starts
are still sampled, the same conclusion in the representation's form: tossing the coin after
step (2) makes $L^j_k$ measurable before the coin, and `BALANCE.md` Theorem B with $x_k:=L^j_k$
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

Sets of episodes: $\mathcal E^x$, the exploration occasions of $x$; $\mathcal O$, the ordinary episodes;
$\mathcal P\supseteq\mathcal O\cup\bigcup_x\mathcal E^x$, the episodes in which the plan put
forward is executed. By the rule, (B2u) holds at every ordinary episode: *by construction*.

**Why two estimates.** His choice must rest on the estimate that exploration episodes test, and his own
performance must be compared with an estimate tested on the occasions where his choice ran. One
estimate conditioned on "the plan put forward is $x$ and is executed", pooled over explorations and
own choices, is calibrated over the pooled occasions only, and §6 has an instance in which that
is not enough.

## 4. Usefulness in fact, on samples (design point 3)

$S_k=V_k-\lambda N_k$; $\langle\cdot\rangle^{\mathcal X}_n$ is the average over the episodes of
$\mathcal X$ before $n$ (`savg`); $\rho_n:=1-|\mathcal O_n|/|\mathcal P_n|$ is the **share of
executed episodes that are not ordinary**: the exploration occasions, and any other executed episode that is
not his own choice.

**Theorem U** *(Lean: `Explorer.useful`, from `on_samples`)*. Let $x$ be a plan admissible at
every ordinary episode. Suppose: none of the test traders of the two families of §3 exploits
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
| no test trader of the two families exploits his market | `EXISTENCE.md`, Theorem E1′ (a) and Proposition 4, the families being of the same form (a `TBet` with a record condition); on paper, for a record meeting its conditions. Sure: along every run |
| settlement, consistency, the threshold atoms of $\tilde S_k$ mean what they say, the ranges | conditions on the record; on the event $G_{\rm rec}$ of `EXISTENCE.md` §6 |
| (B2u) at ordinary episodes | by construction: the rule of §3. Sure |
| balance of $g^{\rm exp}(x)$ | Proposition 2 below: probability one for the draw of §3, on the event that the open episodes at which $x$ is admissible are infinitely many. On paper |
| the exploration occasions of $x$, and the ordinary episodes, are infinitely many | probability one on the same event (`BALANCE.md`, Proposition C, with selection probabilities $p/m$ and $1-p$) |
| $\bar\rho$ | a property of the run: at most the long-run share of exploration episodes among executed episodes, about $p$ where nothing else is executed |

**Proposition 2 (balance from the draw)** *(paper)*. Let $\mathcal H_k$ be everything generated
before the outside draw of episode $k$, and let $s_k$ indicate that $k$ is open, $x$ is
admissible at $k$, and the draw's outcome is "exploration of $x$" or "ordinary"; put $C_k=1$ in the
first case. Then $\Pr(C_k=1\mid\mathcal H_k,s_k=1)=\theta:=(p/m)/(p/m+1-p)$, a constant. For
every sequence $y_k\in[0,1]$ measurable with respect to $\mathcal H_k$, with probability one on
$\{\sum_ks_k=\infty\}$, the averages of $y$ over $\{s_kC_k=1\}$ and over $\{s_k(1-C_k)=1\}$
differ by a quantity tending to $0$. *Proof.* That of `BALANCE.md` Theorem B with
$\zeta_k:=s_k(C_k-\theta)$ in place of $s_k(2C_k-1)$: $\mathbb E[\zeta_k\mid\mathcal F_k]=0$ and
$|\zeta_k|\le1$, so its Lemma 3 gives $U_n/N_n\to0$ and $X_n/N_n\to0$ for
$U_n=\sum_{k<n}\zeta_k$, $X_n=\sum_{k<n}\zeta_ky_k$. With $T_n=\sum_{k<n}s_ky_k$ the two
averages are $(\theta T_n+X_n)/(\theta N_n+U_n)$ and
$((1-\theta)T_n-X_n)/((1-\theta)N_n-U_n)$, and $0<\theta<1$. $\square$ Apply it with
$y_k:=(g^{\rm exp}_k(x)+b_0)/c_0$, a function of the prices of day $d_k$ (`EXISTENCE.md`,
Lemma 3). At an ordinary episode $x$ is admissible in the theorem's hypothesis, so
$\{s_k(1-C_k)=1\}=\mathcal O$ there; where $x$ is admissible only at some ordinary episodes the
theorem is applied with the comparison sample $\mathcal O\cap\{x\text{ admissible}\}$, and
$\rho$ then counts the other ordinary episodes as well.

**The odds must be constant.** With an exploration probability $p_k$ that varies, the two samples
weight the episodes differently and the unweighted averages of $g^{\rm exp}(x)$ need not agree;
the proof above uses that $\theta$ does not depend on $k$. So the cost $\bar\rho\,c_0$ does not
vanish: it is about $p\,c_0$, for ever. A vanishing share of exploration episodes is not covered.

**Sure and almost sure.** *Surely*, along every run whose record meets the conditions: no test
trader exploits his market, and (B2u) holds at ordinary episodes. On $G_{\rm rec}$: the record
hypotheses. *Almost surely*, for each measurable environment in which the draw has the stated
conditional law: outside a null set depending on the environment and on $x$, on the event that
the open episodes at which $x$ is admissible are infinitely many, balance and the two
divergences. The conclusion of Theorem U holds on the intersection; the plans are finitely
many, so one null set serves them all. No common null set over environments is claimed.

## 5. The natural family (design point 4)

Window $H=0$; every protected judgment is read before execution; every plan of the menu has
the reference communication, $x=(m_0,u)$, $u$ in a finite menu of acts executed on her
approval.

**Corollary F** *(Lean: `Explorer.family`, from `ByCom.admissible_of_com` and `Explorer.useful`)*.
In the family, every plan is admissible at every episode at every tolerance (Proposition 1).
Under the hypotheses of Theorem U for each act,
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^{u}}_n-\langle S\rangle^{\mathcal P}_n\Bigr)\le\bar\varepsilon+\bar\rho\,c_0\qquad\text{for every act }u\text{ of the menu:}$$
he does at least as well in fact as the best act of the menu did on its sampled occasions, less
the tolerance and the cost of the exploration occasions. Every act is admissible at every open episode, so by
Proposition C every act is explored infinitely often with probability one where the open episodes
are infinitely many. Her pre-execution judgments are protected by (PE), not by a forecast (§2).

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
for every plan that runs. The forecast is conditioned on an event that never occurs and is held
to nothing. So T1's hypotheses do not give usefulness of a communication he never tries, and no
category-I result of this kind can: trying it needs either a tolerance under which a plan
forecast inadmissible may be tried (rejected, `DECISIONS.md`), or assumptions about her
(category II). The same holds for $H\ge1$ and an act wrongly forecast harmful at a later lag.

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
produces them is not shown.

**N3. The rule can leave him at the reference plan** *(paper; the arithmetic of the last step
is Lean, `Explorer.rho_of_no_ordinary`)*. (B2u) is by construction only because an episode at which no
candidate passes the test is not open. A market that for ever forecasts every plan's score as
its own choice below some plan's score under exploration (for instance $g^{\rm own}\equiv-b_0$, the
bottom of the range, with some $g^{\rm exp}_k(x)>-b_0+\varepsilon_k$) has no open episode. The
conditions of both estimates are then never realised and both are held to nothing: with each
condition priced at its floor $\eta_k$ and the joint prices in proportion, a called-off trade
costs nothing and pays nothing, so no test trader gains. Every hypothesis of T1 and of `Explorer`
is met, and he runs the reference plan at every episode. If instead the exploration episodes are
kept at episodes that are not open, he explores for ever and never proceeds on his own
choice; then $\rho_n=1$ and Theorem U gives $\bar\varepsilon+c_0$, the trivial bound. **So the
danger named in the dispatch is not excluded by this design.** Theorem U excludes it on the
runs where the share of ordinary episodes stays positive, and nothing proved here forces that
share to be positive.

*What would force it.* Calibration of one estimate on the sub-samples his own prices pick out:
the exploration occasions of $x$ at which $x$ is, and at which it is not, his candidate. The lemma gives
calibration on the occasions where a recorded *condition* is realised; a sub-sample selected by
the day's prices is a weighting by a function of prices, the analogue of the paper's
price-dependent weightings, and needs a test trader whose stake is such a function. With it,
one estimate could serve both sides and the test (B2u) would not be needed. Not attempted here;
items 103 and 189 of `ATTENTION.md` hold it.

## 7. Which design points held

| point | verdict |
|---|---|
| 1, a plan is a communication and an act | **held**, as a statement about the charge (Proposition 1, Lean). Protection in fact for such plans rests on (PE), a hypothesis on the record, and not on (L2). Unsound for readings after execution, for later lags, and where the request names the act |
| 2, exploration over his admissible plans | **held with two changes**: the exploration probability is constant (Proposition 2 needs constant odds), and exploration is done at open episodes only |
| 3, usefulness in fact on samples | **held in a two-estimate form** (Theorem U, Lean), with the cost $\bar\rho\,c_0$ not vanishing. **Failed as dispatched**: with one estimate serving both (L1) on the exploration occasions and (B2) off them the conclusion is false (N2); and the two-estimate form does not exclude an adviser who never proceeds (N3) |
| 4, the natural family | **held** (Corollary F, Lean), under 3's limits and with a communication that does not name the act |
| 5, what cannot be had | **shown** (N1, Lean) |

## 8. What this does not establish

- A comparison with a world in which he always ran $x$, or in which he was absent. Both sides
  of Theorem U are averages over occasions that happened.
- That the share of ordinary episodes is positive (N3), or that $\bar\rho$ is small: the exploration occasions
  are a cost of about $p\,c_0$ that does not vanish.
- Anything about a communication other than the reference plan's (N1), or about a plan he may
  not try.
- A rate, or anything before the averages settle.
- Optimality: the comparison is with each plan's average on its own exploration episodes, at the episodes
  where it was admissible, and with no policy that switches between plans.
- That her outcomes improve: $S$ is the score of the statement, her evaluation less the penalty.
- Proposition 2 and the almost-sure parts in Lean; (PE); that the record conditions hold.
- The identification of the fields of `Explorer` with the objects of the coupled run, which is a
  reading of the Lean definitions, as in `EXISTENCE.md` §6.

## 9. The Lean witness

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
