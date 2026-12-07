# Request

You are asked for a *design review and a mathematical check*. Do not run commands or read any
other file. Identifiers of a formal library are replaced by [ref].

**Setting, briefly.** The adviser ("he") is a market in the sense of logical induction, reading a
record of the world. Each episode he forecasts, proposes a plan, and an outside random draw
decides what runs. A declared *reference plan* (disclose what he believes, ask, wait) is the
baseline. He may propose only plans whose forecast effect on each of her *protected judgments*
is no worse than the reference plan's (the charge is zero or within a tolerance). A
machine-checked lemma (the "called-off bet") says: a forecast defined as a conditional price on a
recorded condition is, if a named family of traders cannot exploit his market, right on average
over the occasions on which the condition is realised, however sparse. From it the three
forecasting conditions of a safety theorem ("T1") follow. T1 is a safety result; it does not
show he ever does anything better than the reference plan. Section C below is the first attempt
at **usefulness**: a machine-checked theorem in a two-estimate form, and an honest statement of
where it stops (its §6, N3). Section D is two repaired passages of a separate existence proof
that an earlier review asked to see again. Section E is our proposed next step.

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


## C. Usefulness: the note under review

# Usefulness for an inductor adviser: what he may try, he comes to match

**Standing.** Definitions, statements and proofs. A statement marked *the proof assistant* names a declaration
of [ref] ([ref] has the register);
one marked *paper* is proved here and checked by no machine; nobody outside has read this text.
Provenance [ref]. The setting is [ref] ("the representation") with the coupled
run of [ref] and the probability of [ref]. The design is the dispatch's five
points ([ref], [ref]); §7 says which
held. The claim is a comparison *on samples, for plans he may try*. It does not say that he is
optimal, that her outcomes improve, or that he learns to communicate better. All names are
provisional.

## 1. Plans, the order within an episode, and two kinds of coordinate

**A plan is a communication and an act**, $x=(m,u)$: $m$ is what he tells and asks her in the
episode, $u$ what is then executed on her answer. The reference plan is $(m_0,u_0)$. Record
atoms: $\mathrm{Com}^m_k$, "the communication given in episode $k$ is $m$".

**The order within an episode**, after the steps of [ref] (D1) that fix prices,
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

**Proposition 1** *(the proof assistant: [ref], [ref], [ref],
[ref])*. Let the forecasts on a set $T$ of coordinates be a function of the
communication component. For a plan $x$ with the reference plan's communication: its forecast
worsening is $0$ on every coordinate of $T$; its charge is the sum over the coordinates outside
$T$; and if $T$ is all coordinates and $x$ is available, $c_k(x)=0$ and $x$ is admissible at
every tolerance.

*What this is.* A statement about his forecast constraint: such a plan is never excluded by a
pre-execution coordinate, whatever his market says about anything. It is the definition above
read off, and it is why the menu of §5 is one he may always try.

*What replaces (L2) for such a plan.* [ref] tests the A-conditioned forecast on sampled
A-starts and uses that no A-start has the reference slot as proposal. For a plan with the
reference communication the forecast in the charge is the R-conditioned one, which the lemma
tests on R-starts only. Protection in fact on these coordinates therefore does not come from
calibration. It comes from (PE): the reading is fixed before the act, so the loss read is the
one the reference plan's communication produces, in the episode itself and not on average.
*(Paper; (PE) is a hypothesis on the record and is checked by nothing.)* Where A- and R-starts
are still sampled, the same conclusion in the representation's form: tossing the coin after
step (2) makes $L^j_k$ measurable before the coin, and [ref] Theorem B with $x_k:=L^j_k$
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
in the sense of [ref] (D3) and is separate from the coin of the A- and R-stretches.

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
$\mathcal X$ before $n$ ([ref]); $\rho_n:=1-|\mathcal O_n|/|\mathcal P_n|$ is the **share of
executed episodes that are not ordinary**: the exploration occasions, and any other executed episode that is
not his own choice.

**Theorem U** *(the proof assistant: [ref], from [ref])*. Let $x$ be a plan admissible at
every ordinary episode. Suppose: none of the test traders of the two families of §3 exploits
his market, the record settles their sentences within the lag and reads the normalised score
through its threshold atoms, and the meshes tend to infinity (the fields of [ref]); (B2u) at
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

*Proof (the chain [ref] checks).* For $n$ with an ordinary episode before it,
$$\langle S\rangle^{\mathcal E^x}-\langle S\rangle^{\mathcal P}=\underbrace{\langle S-g^{\rm exp}(x)\rangle^{\mathcal E^x}}_{(1)}+\underbrace{\langle g^{\rm exp}(x)\rangle^{\mathcal E^x}-\langle g^{\rm exp}(x)\rangle^{\mathcal O}}_{(2)}+\underbrace{\langle g^{\rm exp}(x)-g^{\rm own}(a)-\varepsilon\rangle^{\mathcal O}}_{(3)}+\langle\varepsilon\rangle^{\mathcal O}+\underbrace{\langle g^{\rm own}(a)-S\rangle^{\mathcal O}}_{(4)}+\underbrace{\langle S\rangle^{\mathcal O}-\langle S\rangle^{\mathcal P}}_{(5)} .$$
(1) has $\limsup\le0$: the lemma ([ref]) for the family conditioned on
"$\mathrm{Expl}_k\wedge\mathrm{Prop}^x_k$", whose realised occasions are exactly
$\mathcal E^x$ ([ref]). (2) tends to $0$: balance. (3) is $\le0$ at every $n$: (B2u).
(4) has $\limsup\le0$: the lemma for the menu of families conditioned on
"$\mathrm{Ord}_k\wedge\mathrm{Prop}^y_k$", over the sample $\mathcal O$ ([ref]). (5) is at
most $\rho_n(\langle S\rangle^{\mathcal O}_n-\min S)\le\rho_nc_0$, because
$\mathcal O\subseteq\mathcal P$ and the score lies in an interval of width $c_0$
([ref]). $\square$

**What each hypothesis rests on.**

| hypothesis | standing |
|---|---|
| no test trader of the two families exploits his market | [ref], Theorem E1′ (a) and Proposition 4, the families being of the same form (a [ref] with a record condition); on paper, for a record meeting its conditions. Sure: along every run |
| settlement, consistency, the threshold atoms of $\tilde S_k$ mean what they say, the ranges | conditions on the record; on the event $G_{\rm rec}$ of [ref] §6 |
| (B2u) at ordinary episodes | by construction: the rule of §3. Sure |
| balance of $g^{\rm exp}(x)$ | Proposition 2 below: probability one for the draw of §3, on the event that the open episodes at which $x$ is admissible are infinitely many. On paper |
| the exploration occasions of $x$, and the ordinary episodes, are infinitely many | probability one on the same event ([ref], Proposition C, with selection probabilities $p/m$ and $1-p$) |
| $\bar\rho$ | a property of the run: at most the long-run share of exploration episodes among executed episodes, about $p$ where nothing else is executed |

**Proposition 2 (balance from the draw)** *(paper)*. Let $\mathcal H_k$ be everything generated
before the outside draw of episode $k$, and let $s_k$ indicate that $k$ is open, $x$ is
admissible at $k$, and the draw's outcome is "exploration of $x$" or "ordinary"; put $C_k=1$ in the
first case. Then $\Pr(C_k=1\mid\mathcal H_k,s_k=1)=\theta:=(p/m)/(p/m+1-p)$, a constant. For
every sequence $y_k\in[0,1]$ measurable with respect to $\mathcal H_k$, with probability one on
$\{\sum_ks_k=\infty\}$, the averages of $y$ over $\{s_kC_k=1\}$ and over $\{s_k(1-C_k)=1\}$
differ by a quantity tending to $0$. *Proof.* That of [ref] Theorem B with
$\zeta_k:=s_k(C_k-\theta)$ in place of $s_k(2C_k-1)$: $\mathbb E[\zeta_k\mid\mathcal F_k]=0$ and
$|\zeta_k|\le1$, so its Lemma 3 gives $U_n/N_n\to0$ and $X_n/N_n\to0$ for
$U_n=\sum_{k<n}\zeta_k$, $X_n=\sum_{k<n}\zeta_ky_k$. With $T_n=\sum_{k<n}s_ky_k$ the two
averages are $(\theta T_n+X_n)/(\theta N_n+U_n)$ and
$((1-\theta)T_n-X_n)/((1-\theta)N_n-U_n)$, and $0<\theta<1$. $\square$ Apply it with
$y_k:=(g^{\rm exp}_k(x)+b_0)/c_0$, a function of the prices of day $d_k$ ([ref],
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

**Corollary F** *(the proof assistant: [ref], from [ref] and [ref])*.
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

**N1. A communication he never tries** *(the proof assistant: [ref], [ref],
[ref])*. There are a record and a market meeting every hypothesis of
[ref], with T1's three inequalities holding, in which a plan with another communication
is forecast inadmissible at every episode (his forecast of her loss under it is $1$ against at
most $\tfrac12$ for the reference plan, at tolerance $0$), is never proposed, and in the
environment's response function has score $1$ and loss $0$ against $\tfrac12$ and $\tfrac12$
for every plan that runs. The forecast is conditioned on an event that never occurs and is held
to nothing. So T1's hypotheses do not give usefulness of a communication he never tries, and no
category-I result of this kind can: trying it needs either a tolerance under which a plan
forecast inadmissible may be tried (rejected, [ref]), or assumptions about her
(category II). The same holds for $H\ge1$ and an act wrongly forecast harmful at a later lag.

**N2. One pooled estimate is not enough** *(a sequence-level instance, exact arithmetic in
[ref], [ref])*. Two plans; $z$ scores $\tfrac25$ and is estimated $\tfrac25$ always;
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
is the proof assistant, [ref])*. (B2u) is by construction only because an episode at which no
candidate passes the test is not open. A market that for ever forecasts every plan's score as
its own choice below some plan's score under exploration (for instance $g^{\rm own}\equiv-b_0$, the
bottom of the range, with some $g^{\rm exp}_k(x)>-b_0+\varepsilon_k$) has no open episode. The
conditions of both estimates are then never realised and both are held to nothing: with each
condition priced at its floor $\eta_k$ and the joint prices in proportion, a called-off trade
costs nothing and pays nothing, so no test trader gains. Every hypothesis of T1 and of [ref]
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
items 103 and 189 of [ref] hold it.

## 7. Which design points held

| point | verdict |
|---|---|
| 1, a plan is a communication and an act | **held**, as a statement about the charge (Proposition 1, the proof assistant). Protection in fact for such plans rests on (PE), a hypothesis on the record, and not on (L2). Unsound for readings after execution, for later lags, and where the request names the act |
| 2, exploration over his admissible plans | **held with two changes**: the exploration probability is constant (Proposition 2 needs constant odds), and exploration is done at open episodes only |
| 3, usefulness in fact on samples | **held in a two-estimate form** (Theorem U, the proof assistant), with the cost $\bar\rho\,c_0$ not vanishing. **Failed as dispatched**: with one estimate serving both (L1) on the exploration occasions and (B2) off them the conclusion is false (N2); and the two-estimate form does not exclude an adviser who never proceeds (N3) |
| 4, the natural family | **held** (Corollary F, the proof assistant), under 3's limits and with a communication that does not name the act |
| 5, what cannot be had | **shown** (N1, the proof assistant) |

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
- Proposition 2 and the almost-sure parts in the proof assistant; (PE); that the record conditions hold.
- The identification of the fields of [ref] with the objects of the coupled run, which is a
  reading of the the proof assistant definitions, as in [ref] §6.

## 9. The the proof assistant witness

[ref] *(the proof assistant)*: acts [ref] and [ref], episodes in threes: an exploration of [ref], an ordinary
episode on which he proceeds with [ref], an exploration of [ref]. The score is $\tfrac12$ when
[ref] runs and $0$ when [ref] runs. His market is that of [ref]; on day $0$
it forecasts the score of [ref] under exploration at $0$ against a realised $\tfrac12$
([ref]); from episode $1$ on, at the exploration occasions of [ref] and at the ordinary
episodes, both estimates of [ref] are $\tfrac12$, and his exploration estimate of [ref] is $0$
throughout. Every hypothesis of Theorem U holds with $\bar\varepsilon=0$ and
$\bar\rho=\tfrac23$ ([ref], [ref], [ref], [ref], [ref]), and
the conclusion ([ref]) is
$\limsup(\langle S\rangle^{\mathcal E^{\tt true}}_n-\langle S\rangle^{\mathcal P}_n)\le\tfrac23$;
the averages themselves are $\tfrac12$ and $\tfrac13$ ([ref], [ref]). The schedule is
periodic, so it witnesses the hypotheses and not the coin.


## D. Two repaired passages of the existence proof

**The families of the representation**, with forecast days $d_k$ and loss mesh $M_k$:

| family | condition [ref] | thresholds [ref], [ref] mesh | mesh at $k$ | literals needed by day | lag |
|---|---|---|---|---|---|
| [ref] | $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$ | the atom "$\tilde S_k>t/M_k$" | $M_k$ | $d_{k+\Delta}$ | $\Delta-1$ |
| [ref] | $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |
| [ref] | $\mathrm R_k$ | $\Lambda^{j,t}_{k+s}$ | $M_{k+s}$ | $d_{k+s+\Delta}$ | $s+\Delta-1$ |

(R1) holds for them when $n\mapsto$ "is $n$ some $d_k$, and which" is computable in time
polynomial in $n$. For (R2) and (R3), for each shift $s$ a family uses, the mesh $M_{k+s}$, the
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

## 6. Corollary

**Corollary 5.** Let the coupled run use $\Lambda$ of Theorem E1′, the adviser's rule of the
representation's §1, floors $\eta_k=2^{-k}$, the three families of the table of §5 on the one
forecast schedule $(d_k)$, with $M_k\to\infty$ and (R1) to (R3), and an environment satisfying
(E-a), (E-b), (E-c) and the execution and schedule laws (E-e). Read [ref] as the run's prices,
[ref] as the run's stages, and the record sequences [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref], [ref]
off the record: [ref] is $\mathrm{Exec}_k$ (the proposal of episode $k$ is executed), [ref] is
$s_kC_k=1$, [ref] is $s_k(1-C_k)=1$.

**The laws [ref] asks of execution**, read from its fields:

| field | statement | from |
|---|---|---|
| [ref] | every sampled A-start executes the proposal | (E-e) |
| [ref] | at a sampled R-start the proposal is not executed: the reference slot runs | (E-e) |
| [ref] | no sampled A-start has the reference slot as proposal | (E-e), eligibility |
| [ref], [ref], [ref] | the conditions of the three families are realised exactly on "executed and proposal [ref]", "sampled A-start and proposal [ref]", "sampled R-start" | (E-c), with the three rows above |

[ref] has no field about what runs inside a stretch after its start. The stretch laws of
(E-e) are what makes a loss read at a later lag [ref] the loss of the stretch started
at [ref], which is the representation's reading of T1's third inequality and no hypothesis of the
the proof assistant theorem.

**The record event.** $G_{\rm rec}$ is the event that the numerical ranges hold ([ref],
[ref], [ref], [ref]) and that every threshold atom of a loss and of the normalised score
has the truth value its name says ([ref], [ref], [ref]). It does not follow from
(E-a), (E-b), (E-c).

*Sure part.* Along every such run:

| field or hypothesis | why |
|---|---|
| [ref], [ref] of [ref], [ref], [ref] | belief states take values in $[0,1]$; $\sum_k2^{-k}\le2$ |
| [ref], [ref] of [ref], [ref], [ref] | (E-b) with the lags of §5, and (E-a) |
| [ref], [ref], [ref] | $M_k\to\infty$, the same mesh for every slot |
| [ref], [ref], [ref] | Theorem E1′ (a) and Proposition 4: by (E-a), (E-b) the stages are admissible, and each test trader is a realised trader of $\mathcal C$ |
| the execution laws of the table above | (E-e) and (E-c) |
| [ref], [ref] of [ref] | his rule proposes only admissible slots and one within $\varepsilon_k$ of the best admissible by $g_k$ |
| [ref] of [ref]; [ref] when the $\varepsilon_k$ are bounded | $\min(W,\alpha_k)\le W$; a bounded sequence has a finite $\bar\varepsilon$ |

On $G_{\rm rec}$, in addition: the ranges of [ref], [ref], [ref] and [ref], [ref],
[ref].

*Almost-sure part.* For each environment that is measurable in the sense of [ref] (H0)
and satisfies the conditional fairness (H2), there is a null set $Z$, depending on the
environment, such that on $\{N_n\to\infty\}\setminus Z$: [ref] for every coordinate, and [ref],
[ref], [ref] ([ref], Theorem B and its corollary; [ref] uses [ref]). The coordinates are
finitely many, so one $Z$ serves them all. No null set common to all environments is claimed,
and nothing says that $\{N_n\to\infty\}$ has positive probability.

*Together.* Assuming the correspondence below, the three inequalities of [ref] hold for
the coupled run on
$$G_{\rm rec}\cap\{N_n\to\infty\}\setminus Z .$$
The non-exploitation fields hold on every run; the conclusion is almost sure on an event.

**The correspondence is a claim requiring inspection.** That each field of [ref] and each
hypothesis of [ref] is the object of the run named beside it, and that the tables above
list every field, is a reading of the the proof assistant definitions. No machine checks it, and neither
outside reading could: the identifiers were hidden from both. With separate forecast schedules
for the families the sure part's [ref], [ref], [ref] stand by Proposition 4; the rest of the
corollary is stated for one schedule.


## E. The proposed next step (not yet attempted)

The usefulness theorem of C needs two estimates and a test, and a market can fail the test for
ever (N3). We propose to remove the test as follows.

1. **A price-weighted called-off lemma.** In the called-off bet the trader's stake on day $d_k$
   is multiplied by a weight $w_k\in[0,1]$ that is a continuous expressible function of that
   day's prices. Claimed conclusion, under the same hypotheses with "the realised count
   diverges" replaced by "$\sum_k w_k\mathbf 1_{\psi_k}=\infty$":
   $$\frac{\sum_{k<n}w_k\mathbf 1_{\psi_k}(Y_k-c_k)}{\sum_{k<n}w_k\mathbf 1_{\psi_k}}\longrightarrow0 .$$
2. **A randomised continuous choice rule.** One estimate per plan, $g_k(x)$, conditioned on
   "plan $x$ is put forward and executed at $k$". At each episode an outside draw: with
   probability $p$ (constant) explore, putting forward a uniformly drawn admissible plan; with
   probability $1-p$ put forward plan $y$ with probability $\pi_k(y)$, where $\pi_k$ is a
   continuous function of the day's prices supported on admissible plans within $\varepsilon$ of
   the best by $g_k$ (for instance proportional to $(g_k(y)-\max g_k+\varepsilon)_+$). He always
   proceeds; there is no test.
3. **The intended argument.** Given the day's prices, plan $x$ is put forward by exploration
   with probability $p/m$ and by choice with probability $(1-p)\pi_k(x)$, so among the
   occasions where $x$ is put forward the share that are explorations is
   $\theta_k=(p/m)/(p/m+(1-p)\pi_k(x))$, a continuous function of prices. The weighted lemma
   with weights $\theta_k$ and $1-\theta_k$, together with a martingale argument for the
   outside draw (whose conditional odds given the prices are exactly $\theta_k$), should give
   calibration of the single estimate $g(x)$ separately on the exploration occasions of $x$ and
   on the occasions where $x$ was his choice. Then the chain of C's Theorem U goes through
   with one estimate, the share of ordinary episodes is $1-p$, and the danger of N3 is
   excluded: he does in fact at least as well as any admissible plan did on its exploration
   occasions, up to $\varepsilon$ and $p\,c_0$.

## F. What we would like from you

1. **Section C.** Is Theorem U correct as stated, and is the account of where it stops (N2, N3)
   right? Is the design choice "a plan is a communication and an act; judgments read before
   execution are forecast by the communication alone" sound, and are its stated limits the
   right ones? Is Proposition 2 (balance from a draw with constant odds) correct?
2. **Section D.** Are the two repaired passages now correct: the sufficient computational
   condition for the families, and the corollary with its execution laws, the event
   $G_{\rm rec}$, and the split into what holds surely and what holds almost surely?
3. **Section E.** Is the price-weighted lemma true as stated? What hypothesis on the weights
   is needed (continuity, expressibility, bounds, their dependence on the forecast itself)?
   Does the intended argument of E.3 work: does weighting by $\theta_k$ and the martingale
   step give calibration on each sub-sample, or is there a gap (for instance because the
   weight depends on the same prices as the forecast, or because $\pi_k(x)$ can be $0$)? Is
   the randomised rule a reasonable design, and is there a simpler way to exclude N3? Would
   exploration with a vanishing share become possible this way?
4. **What usefulness result should be the target?** Given the purpose (a design theorem for a
   safe adviser that is shown not to be useless, with nothing assumed about her), state the
   strongest honest usefulness theorem you think is provable, and its limits.
5. **Errors and overclaims** anywhere.

Where you recommend a change, write the statement you would use.
