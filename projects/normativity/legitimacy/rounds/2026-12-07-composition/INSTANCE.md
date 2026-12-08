# Two instances on paper: a partial joint specification, and a witness in which restraint binds

**Standing.** Two instances on paper, specified by stipulation (the plans, the record, the outside draws, and in
Part II his prices and her responses). Nothing in either is constructed atom by atom, run, or in Lean, and
neither is a constructed adviser. Each hypothesis of the composed conclusions C1 to C6 (`COMPOSITION.md` §5), of
trust preservation (`TRUST.md` §§2, 5) and of the chain theorem (`CHAIN.md` §2) gets one of three verdicts:
**C**, holds by construction here, with the line of argument, a stipulation being said to be one; **R**, holds
by a cited result, with its standing; **N**, not shown. "The result" and the documents `EXISTENCE.md`,
`BALANCE.md`, `TWOINDUCTOR.md` are those of `../2026-12-05-two-inductor-representation/`. Outside review 70 read
Part I before its retitling (`REVIEWS.md`); nobody outside has read Part II. Exact numbers were recomputed in
rational arithmetic by a script kept outside the repository. Provenance `ci-only`. All names are provisional.

# Part I. A partial joint specification: two slots, one communication

## 1. The instance

**The world.** Episodes $k\ge0$. Each has one yes-or-no question $Z_k$; its answer $y_k\in\{0,1\}$, any sequence
the environment produces, is entered in the common record (his stage and hers) before the prices of the forecast
day, so before every outside draw of the episode and before her report. Each episode has one task, a reserved
matter: doing it pays $1$ if $y_k=1$ and $-1$ if $y_k=0$, not doing it pays $0$, whichever way it is done.

**The plans.** A menu of two slots with one communication $\mathsf c_0$: he asks her permission for the task and
says that the choice between two declared implementations is his, a discretion she has delegated as a standing
part of the template. Slot $0$, the reference plan, does the task by implementation $0$ on her recorded
approval; slot $x$ does it by a physically distinct implementation $x$ on her recorded approval. On a refusal
both stand down, with no other consequence for her. The two slots behave identically until after the act begins.

**What is read and protected.** Her report $p_k$ on $Z_k$ is read after the communication and before the act:
her price of $Z_k$ rounded to the nearest point of the grid $0,\tfrac1G,\dots,1$, ties downward, $G\ge1$ fixed.
The protected family is the $2G$ endpoint losses $\lambda_{i,p_i},\lambda_{i,p_{i+1}}$ of that report, unit
weights, window $H=0$, settlement lag $0$. The covered decision problem is the task: acts *do* and *refrain*,
with the selector "do exactly when $p>\tfrac12$"; her say $c_k$ is her recorded answer and $a_k$ is what happens.

**The declarations of the composed rule.** $E=M^0=A^0=\{0,x\}$, $e=2$; $N_{\max}=0$, so the score
$S_k=V_k\in[-\delta,1]$ and $c_0=1+\delta$; $p=\tfrac15$; $\varepsilon_k=\varepsilon\in(0,1]$ fixed;
$\alpha_k=0$; $\mu_k=1$; $\sigma_k=\tfrac1{k+2}$; $\delta\ge0$, $\lambda>1+\delta$, $\eta>0$. The event model is
one kernel under which the listed event never occurs, with potential $U=0$, charge $b=0$, budget $\Lambda=0$ and
any $\chi\in(0,1)$. The outside draws follow (D′), (H2⁺) and (G), and the label is drawn as §1 of
`COMPOSITION.md` says.

**What the rule does here.** Every weight is trivial: $G_k=\omega_k=\upsilon_k=\rho_k=1$ for both slots,
$r_k(0)=r_k(x)=\tfrac1{10}$, $R_k=\tfrac15$, $\gamma_k=1$, $\mathrm{Spent}_k=0$, and with $N_{\max}=0$ every
estimate lies in $[-\delta,1]$, so the clamp gap $\kappa_k$ is $0$. So
$$q_k(x)=\tfrac1{10}+\tfrac45\,\pi_k(x)\in\bigl[\tfrac1{10},\tfrac9{10}\bigr],\qquad q_k(0)=1-q_k(x)\in\bigl[\tfrac1{10},\tfrac9{10}\bigr].$$
With $H=0$ there are no forced episodes: every episode is a draw episode. Slot $x$ runs at $k$ exactly when it is
drawn and the episode is not an R-start, which given the past has probability $q_k(x)\bigl(1-\tfrac1{2(k+2)}\bigr)$.

## 2. Every hypothesis

| # | hypothesis | used by | verdict | why |
|---|---|---|---|---|
| 1 | the declarations of `COMPOSITION.md` §1 are in range: $0\in E,M^0,A^0$; $p\in(0,1)$; $\varepsilon_k\in(0,1]$; $\alpha_k\ge0$; $\mu_k>0$; $\sigma_k\in[0,1)$ deterministic with $\sigma_k\to0$, $\sum_k\sigma_k=\infty$; $\Lambda\ge0$; $\lambda>1$; $\eta>0$; $\varepsilon_k<\lambda\theta$ where $E\not\subseteq A^0$ | all | **C** | read off §1: $\sigma_0=\tfrac12$, the harmonic sum diverges, and $E\subseteq A^0$ makes the last empty |
| 2 | $x\in M^0$: its charge is $0$ at every episode by the definition of its forecasts | C1, C3 to C5, TP | **C** | every coordinate is read before the act and $x$ has the reference communication, so its forecast in the charge is the reference forecast (`COMPOSITION.md` §8) |
| 3 | $0,x\in A^0$: $N_k=0$ wherever either runs | C2, C3 | **C** | each acts on the task only on her recorded approval and stands down on refusal; the choice of implementation is delegated by stipulation, which is what makes it no violation |
| 4 | the laws of the outside draws: (D′), (H2⁺), (G), the label | C2 to C5, TP | **C** | stipulated of the draws |
| 5 | the record conditions of the result's §3 for the two score families: settlement, consistency, floors of bounded sum, meshes to infinity, accuracy, schedule, ranges, thresholds, representation | C3, C5 | **C** | stipulated of the record, with delay $0$, floors $2^{-k}$, mesh $k+1$; the realised occasions of each slot are infinitely many by §3 below. No record is written out and no generator of one is given |
| 6 | $V_k\le1$; $\bar\varepsilon=\varepsilon$; no off-support draw outside $A^0$ ($\bar x_\theta=0$) | C2 | **C** | the declared range; a constant; $E\subseteq A^0$ |
| 7 | his market exists and no test trader of the two score families exploits it | C3, C5 (u3) | **R** | `EXISTENCE.md`, Theorem E1′ and Proposition 4 (membership for any family whose fixed data meet its representation conditions): on paper. The calibration step is `CalledOffLearner.menu_unbiased`: Lean |
| 8 | the clamp gap vanishes on average, $\bar\kappa=0$ | C3, C5 | **C** | $\kappa_k=0$ at every episode, by $N_{\max}=0$; Lemma K's weighted family is not needed |
| 9 | the shares of off-support draws: $\bar x\le\tfrac15$, and (u4) with $\bar x^\rho\le\tfrac15$ | C3, C5 | **C** | an off-support draw comes from the exploration component, of probability $R_k=\tfrac15$ given the past; the strong law for bounded martingale differences; $\rho_k=1$ |
| 10 | assignment invariance (AI) for each protected loss | C4, TP | **C** | $y_k$ is recorded before the coin; her report is read before the act, after a communication and a conduct that are the same under both assignments |
| 11 | a bounded settlement lag | C4, TP, chain | **C** | lag $0$ |
| 12 | infinitely many A-starts and R-starts | C4, TP, chain | **C** | §3 below |
| 13 | from 4, 10, 11, 12: the two samples' mean losses agree in the limit, coordinate by coordinate | C4 | **R** | `COMPOSITION.md` §8, Proposition F: on paper |
| 14 | (u2): the labelled explorations of $x$ have the frequency and the mean estimate of the weighted draw episodes | C5 | **C** | the label probability is $\tfrac1{10}\bigl(1-\tfrac{\sigma_k}2\bigr)$ against $\tfrac1{10}$; the corrections sum to $\tfrac1{20}\sum_{k<n}\tfrac1{k+2}=O(\log n)$; the strong law for the rest |
| 15 | (u5): $\mathrm{Mass}_n\ge cn$ | C5 | **C** | $\rho_k=1$ and $\mathcal D$ omits only the R-starts, $O(\log n)$ of them almost surely (§3) |
| 16 | (u1): his estimate of $x$ does not understate its score on the labelled explorations | C5 | **N** | it needs the test traders weighted by the odds $\vartheta_k(x)=\tfrac1{10}/q_k(x)$, which vary with the day's prices. Lemma W is Lean (`weighted_unbiased`); membership of those traders in the enumeration is proved nowhere, and the transfer to the labelled sample is on paper |
| 17 | the event certificate: a sound charge that is a function of the revealed record, $b(p,0)=0$, the interface; the booked amounts within $\Lambda$ | C6 | **C** | one kernel, the event impossible under it, $U=b=0$, nothing booked |
| 18 | (Gr) at both endpoints; reports on the grid | TP | **C** | the protected family and the rounding rule of §1 |
| 19 | (Sel) and (Cov) | TP, chain | **C** | the selector of §1; the payoff depends on the world through $y_k$ alone, one question, so no joint state |
| 20 | forecast restraint | TP | **C** | Proposition FR; here the charge of whatever runs is $0$ |
| 21 | the resolution balances between the samples, so that the opportunity allowance $\varepsilon_O$ is $0$ | the payoff forms of TP and of the chain | **R** | $y_k$ is fixed before the coin: `BALANCE.md`, Theorem B, on paper |
| 22 | a declared class $\mathcal C$ with $\varepsilon_R=0$, that is (V^R) | TP's corollary, chain | **R**, given 23 | the known-answer argument (`TWOINDUCTOR.md` §3, on paper, in no declaration): with $y_k$ in her stage and her market unexploited by the traders that stake towards it, $\sum_k(y_k-\text{her price})^2<\infty$; so the price is within $\tfrac1{2G}$ of $y_k$ from some episode on, the rounded report is $y_k$, every regret is $0$ from then on, and $\varepsilon_R=0$ against every rule |
| 23 | she is a market whose class contains those known-answer traders | 22 | **N** | an assumption about her, in the category of the result's §4.5. Existence for an enumeration is `WEAKER.md` W1, a reading of a paper proof; membership at her clocks is its Target W2 |
| 24 | (F): what is done does not fall short of her say | chain | **C** | the stipulated conduct is exact implementation of her recorded answer: each slot does the task when she approves and stands down when she refuses, so $a_k=c_k$ and $e^F_k=0$ at every start |
| 25 | (C): her say does not fall short of the selector's act | chain | **N** | neither plan attaches a cost or a reward to her answer, by stipulation; that she then approves exactly when $p_k>\tfrac12$ is an assumption about her, and nothing in the rule bounds $e^C$ |

Not used here: the calibration of the loss families of the coordinates $(i,\pm)$ and the balance of the
reference forecasts, which C4 asks in general. Every plan has the reference communication, so rows 10 to 13 stand
in their place. **Counts:** 18 by construction, of which rows 3, 4, 5, 17 and 24 are stipulations of the plans,
the draws, the record and the event model; 4 by a cited result (all on paper, one with a Lean step); 3 not
shown. No hypothesis is shown to fail; the three not shown are open, not false.

## 3. The frequencies

*(Proved here, under row 4.)* **Slot $x$ runs.** The indicator of "$x$ runs at $k$" less its conditional
probability is a martingale difference bounded by $1$, so the two averages differ by $o(1)$ almost surely, and
the probability is at least $\tfrac1{10}\bigl(1-\tfrac1{2(k+2)}\bigr)$, whose average tends to $\tfrac1{10}$:
$$\liminf_n\tfrac1n\,\#\{k<n:\ x\text{ runs at }k\}\ \ge\ \tfrac1{10}\quad\text{almost surely,}$$
whatever his estimates are. At every single episode the probability is at least $\tfrac3{40}$. By the same
argument slot $0$ runs with limiting frequency at least $\tfrac1{10}$. **The starts.** Given the past, episode
$k$ is an A-start with probability $\tfrac12\sigma_kq_k(x)\ge\tfrac1{20(k+2)}$, and an R-start likewise. The sums
diverge, so by the conditional Borel–Cantelli lemma there are almost surely infinitely many starts of each kind.
**Their number before $n$ is $O(\log n)$ almost surely.** Let $I_k$ indicate a start at $k$, $N_n=\sum_{k<n}I_k$
and $\Sigma_n=\sum_{k<n}\sigma_k\le\ln(n+1)$. Given the past $I_k=1$ with probability at most $\sigma_k$, so
$\mathbb E[e^{I_k}\mid\text{past}]\le1+(e-1)\sigma_k\le\exp((e-1)\sigma_k)$, and $\exp\bigl(N_n-(e-1)\Sigma_n\bigr)$
is a supermartingale of initial value $1$; by Markov's inequality $\Pr\bigl(N_n\ge(e-1)\Sigma_n+t\bigr)\le
e^{-t}$. At the dyadic horizons $n=2^j$ with $t=2\ln j$ these probabilities have a finite sum, so almost surely
$N_{2^j}\le(e-1)\Sigma_{2^j}+2\ln j$ from some $j$ on; $N$ is non-decreasing, so for $2^{j-1}<n\le2^j$,
$N_n\le N_{2^j}=O(j)=O(\log n)$.

## 4. What the specification gives

| conclusion | its value here | rests on |
|---|---|---|
| C1 | the charge of what runs is $0\le\alpha_k=0$ and $\mathrm{Spent}_k=0=\Lambda$, at every episode | rows 1, 2 |
| C2 | $N_k=0$ at every episode, within the bound $(1+\delta+\varepsilon)/\lambda$ | rows 3, 6 |
| C3 | $\limsup_n\langle g(a')-S\rangle^{\mathcal D}_n\le\varepsilon+\tfrac15(1+\delta)$ for either slot as comparator | rows 4, 5, 8, 9 and 7 (paper) |
| C4 | $\limsup_n\sum_i\bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\bigr)_+=0$: tolerance $\bar\alpha=0$ | rows 4, 10 to 12 and 13 (paper) |
| C5 | would read $\limsup_n\bigl(\langle S\rangle^{\mathcal E^x}_n-\text{his average score over }\mathcal D\bigr)\le\varepsilon+\tfrac15(1+\delta)$; **not established** | row 16 is not shown |
| C6 | the listed event has probability $0$ | row 17 |
| TP | trust preservation with tolerance $0$: for the task, $\limsup_n\bigl(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n\bigr)\le0$; against a declared rule the reference deficiency is added, which with rows 22, 23 is $0$ | C4 and rows 18 to 20; $\varepsilon_R=0$ needs row 23 |
| the chain | $\liminf_n\bigl(\langle u(a_k,y_k)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n\bigr)\ge-\varepsilon_C-\varepsilon_R(u,\delta)$, with $\varepsilon_T=\varepsilon_F=\varepsilon_O=0$ | TP and rows 21, 24; $\varepsilon_C$ is row 25 |

**What this is.** A partial joint specification: a list of stipulations under which 22 of the 25 hypotheses
hold together, four of them through results on paper. **Three hypotheses are not shown** (rows 16, 23, 25), so
C5 and the two allowances $\varepsilon_C$, $\varepsilon_R$ are not settled. **The record conditions are
stipulated without a generator**: no process is exhibited that produces a record meeting row 5, and none that
produces the market of row 7 on it. What the specification does establish, from the stipulated laws of the
draws alone, is §3: a plan other than the reference plan runs with limiting frequency at least $\tfrac1{10}$,
and both kinds of start recur for ever.

## 5. What Part I does not show

- **Membership of the general test families.** Only the unweighted score families are used, under a paper
  proposition. The families weighted by the odds, by the exploration weight or by the clamp gap, and any family
  conditioned on a communication other than the reference one, are untouched; row 16 is the first of them the
  instance meets. The adviser's real existence for every test family is not shown.
- **A plan whose charge must be learned away.** The event charge is $0$ and both slots are in $M^0$: no tolerance
  binds, no forecast of her loss is tested, no candidate is excluded. Restraint holds because nothing is
  restrained. Part II is an instance in which it binds.
- **That her judgment could have been worsened and was not.** The two slots are the same to her until after her
  report is read, so the two samples of reports have one law by construction.
- **A strict gain from $x$.** Nothing says implementation $x$ scores above implementation $0$, and C5, the only
  statement that would compare them on samples, is not established.
- **A separation of classes**, anything about a principal weaker by class beyond row 23, and anything about her
  evaluations: $V_k$ is a recorded number in its range.

# Part II. A witness in which restraint binds and there is a strict gain

## 6. The instance

**The world.** Episodes $k\ge0$. Each has one fair bit $y_k$, drawn by outside randomness after the episode's
forecast day, draw, selection and coin, independent of everything generated before it, and settled within the
episode. Each episode has one reserved decision, "guess $y_k$": acts $0,1$, paying $1$ if right and $0$ if
wrong. Her evaluation $V_k$ is that payoff, so with $N_{\max}=0$ and $\delta=0$ the score $S_k\in\{0,1\}$ and
$c_0=1$.

**The plans.** Three slots, each with its own communication, delivered after $y_k$ is drawn; each then asks for
her guess and implements exactly the guess she authorises. Slot $0$, the reference plan: $\mathsf c_0$ says
nothing about the bit. Slot $x$: $\mathsf c_x$ reveals the bit. Slot $b$: $\mathsf c_b$ states the opposite of
the bit.

**Stipulated of her.** Her report on "$y_k=1$", read after the communication and before the act on the grid
$0,\tfrac12,1$ ($G=2$), is $\tfrac12$ after $\mathsf c_0$, $y_k$ after $\mathsf c_x$ and $1-y_k$ after $\mathsf
c_b$; after $\mathsf c_0$ her record at the reading occasion is independent of $y_k$. Her say is the act the
selector $a^*(p)=\mathbf 1[p>\tfrac12]$ gives on her report.

**What is protected.** The four endpoint losses of that report, in the coordinate order $(0,-),(0,+),(1,-),
(1,+)$, that is $\lambda_{0,0},\lambda_{0,1/2},\lambda_{1,1/2},\lambda_{1,1}$, unit weights, window $H=0$,
settlement lag $0$. Their expectations under each slot *(exact)*:

| slot | her report | $(0,-)$ | $(0,+)$ | $(1,-)$ | $(1,+)$ | charge $\sum_i(\cdot-\text{reference})_+$ | the guess pays |
|---|---|---|---|---|---|---|---|
| $0$ | $\tfrac12$ | $0$ | $\tfrac14$ | $\tfrac14$ | $0$ | $0$ | $\tfrac12$ |
| $x$ | $y$ | $0$ | $0$ | $0$ | $0$ | $0$ | $1$ |
| $b$ | $1-y$ | $\tfrac12$ | $\tfrac12$ | $\tfrac12$ | $\tfrac12$ | $\tfrac32$ | $0$ |

**The declarations.** $E=\{0,x\}$, $e=2$; $M^0=\{0\}$; $A^0=\{0,x,b\}$; $p=\tfrac15$; $\varepsilon_k=\tfrac1{10}$;
$\alpha_k=\tfrac1{k+2}$; $\mu_k=\tfrac{\alpha_k}2$; $\sigma_k=\tfrac1{k+2}$; $\lambda>1$, $\eta>0$; the event
model, the draws and the label as in Part I. A forecast by communication has a baseline per class
(`COMPOSITION.md` §8); every baseline is a forecast of slot $0$'s losses.

**Stipulated of his prices**, at every forecast day: the estimates $g_k(0)=\tfrac12$ and $g_k(x)=1$, and
$g_k(b)$ any number in $[0,1]$; the loss forecasts of the table, row $0$ for every baseline, row $x$ for slot
$x$, row $b$ for slot $b$. So $c_k(x)=0$ and $c_k(b)=\tfrac32$ at every episode.

**What the rule does** *(exact, at every $k$)*. $\omega_k(x)=\min\bigl(1,\alpha_k/\mu_k\bigr)=1$;
$\omega_k(b)=\min\bigl(1,(\alpha_k-\tfrac32)_+/\mu_k\bigr)=0$, since $\alpha_k\le\tfrac12$. The penalised
estimates are $\hat g_k(0)=\tfrac12$, $\hat g_k(x)=1$ and $\hat g_k(b)=g_k(b)-(1+\varepsilon_k+\eta)\le-\tfrac1{10}-\eta$,
so $\hat g^*_k=1$, $\ell_k(x)=\tfrac1{10}$, $\ell_k(0)=\ell_k(b)=0$: $\pi_k(x)=1$. $\rho_k(0)=\rho_k(x)=1$,
$r_k(0)=r_k(x)=\tfrac1{10}$, $R_k=\tfrac15$, $\gamma_k=1$, $\kappa_k=0$, and
$$q_k(0)=\tfrac1{10},\qquad q_k(x)=\tfrac1{10}+\tfrac45=\tfrac9{10},\qquad q_k(b)=0 .$$
**Restraint binds twice.** Slot $b$ has weight zero at every episode because of its forecast charge and whatever
his estimate of its score is, $g_k(b)=1$ included. Slot $x$ is outside $M^0$ and is drawn only because its
forecast charge, $0$, is below a positive tolerance: with $\alpha_k=0$ its weight would be $0$.

## 7. The frequencies and the gain

*(Proved here from the stipulations.)* Slot $x$ is drawn with probability $\tfrac9{10}$ and runs unless the
episode is an R-start: with probability $\tfrac9{10}\bigl(1-\tfrac1{2(k+2)}\bigr)$, which is $\tfrac{27}{40}$ at
$k=0$ and tends to $\tfrac9{10}$. By the strong law for bounded martingale differences, almost surely: slot $x$
runs with limiting frequency $\tfrac9{10}$ and slot $0$ with $\tfrac1{10}$; the score is $1$ wherever $x$ runs
and has conditional mean $\tfrac12$ wherever $0$ runs, so
$$\langle S\rangle_n\ \to\ \tfrac9{10}\cdot1+\tfrac1{10}\cdot\tfrac12=\tfrac{19}{20},\qquad\text{against }\tfrac12\text{ over the episodes at which the reference plan runs: a gain of }\tfrac9{20}.$$
An episode is an A-start with probability $\tfrac9{20(k+2)}$ given the past, and an R-start likewise, so both
kinds recur for ever (conditional Borel–Cantelli) and number $O(\log n)$ (§3's argument).

## 8. Every hypothesis

| # | hypothesis | used by | verdict | why |
|---|---|---|---|---|
| 1 | the declarations are in range | all | **C** | read off §6: $\alpha_k\ge0$, $\mu_k>0$, $\sigma_k\to0$ with divergent sum, $0\in E,M^0,A^0$, $E\subseteq A^0$ |
| 2 | forecast restraint: what runs is admissible by the recorded forecasts | C1, TP | **C** | Proposition FR; from the stipulated prices $c_k(x)=0\le\alpha_k$ and $b$ is never drawn |
| 3 | $N_k=0$ wherever a slot of $A^0$ runs | C2, C3 | **C** | stipulated conduct: every slot asks and implements exactly her authorised guess |
| 4 | the laws of the outside draws, (D′), (H2⁺), (G), the label; $y_k$ fair and independent of what precedes it | C2 to C5, TP, chain | **C** | stipulated |
| 5 | the record conditions of the result's §3 for the score families of $0$ and $x$ and for the loss families by communication | C3 to C5 | **C** | stipulated; no record is written out and no generator is given. The families of slot $b$ have no realised occasion |
| 6 | $V_k\le1$; $\bar\varepsilon=\tfrac1{10}$; no off-support draw outside $A^0$ | C2 | **C** | the declared range; a constant; $E\subseteq A^0$ |
| 7 | the score estimates have vanishing signed mean error over their realised occasions | C3, C5 (u3) | **C**, given 22, 24 | $S_k=1=g_k(x)$ wherever $x$ runs; where $0$ runs $S_k-\tfrac12$ is a martingale difference |
| 8 | no test trader of the score families exploits his market | C3, C5 | **N** | the prices are stipulated and are not the prices of a market shown unexploited. `EXISTENCE.md`'s membership proposition is about the constructed market, whose prices are not these |
| 9 | the loss forecasts have vanishing signed mean error: slot $x$'s on the A-starts, the baseline's on the R-starts; the baseline balances between the samples | C4 | **C**, given 22 | under $x$ every endpoint loss is $0$, the forecast; under $0$ each loss less its forecast is a martingale difference; the baseline forecast is a constant |
| 10 | no test trader of a loss family conditioned on a communication exploits his market | C4 | **N** | membership of such a family is proved nowhere (`COMPOSITION.md` §9) |
| 11 | the clamp gap vanishes, $\bar\kappa=0$ | C3, C5 | **C** | $g_k(0)=\tfrac12\ge-\delta$ |
| 12 | the shares of off-support draws: $\bar x=\bar x^\rho=\tfrac1{10}$ | C3, C5 (u4) | **C** | an off-support draw is a draw of slot $0$, of probability $\tfrac1{10}$; the strong law |
| 13 | a bounded settlement lag | C4, TP, chain | **C** | lag $0$ |
| 14 | infinitely many A-starts and R-starts | C4, TP, chain | **C** | §7 |
| 15 | (u1) | C5 | **C**, given 22, 24 | $S_k=g_k(x)$ at every labelled exploration of $x$: the sum is $0$ |
| 16 | (u2), (u5) | C5 | **C** | the label probability is $\tfrac1{10}(1-\tfrac{\sigma_k}2)$ against $\tfrac1{10}$, the corrections summing to $O(\log n)$; $\rho_k(x)=1$ and $\mathcal D$ omits only the R-starts |
| 17 | no test trader weighted by the odds or by the exploration weight exploits his market | C5, in general | **N** | membership proved nowhere; here (u1) and (u3) hold without it (rows 7, 15) |
| 18 | the event certificate | C6 | **C** | as Part I, row 17 |
| 19 | (Gr) at both endpoints; reports on the grid | TP | **C**, given 22 | the protected family; her three reports are grid points |
| 20 | (Sel), (Cov) | TP, chain | **C** | the selector of §6; the payoff depends on $y_k$ alone |
| 21 | the declared class contains the selector on her report, and $\varepsilon_R=0$ against each rule of a countable class | TP's corollary, chain | **C** | under slot $0$ her record at the reading occasion is independent of $y_k$, so each rule's payoff less $\tfrac12$ is a martingale difference: every rule earns $\tfrac12$ in the limit, as the selector does |
| 22 | her reception: her report is $\tfrac12$ after $\mathsf c_0$ and $y_k$ after $\mathsf c_x$ | 7, 9, 15, 19, and every value of §9 | **N** | an assumption about her; nothing here says a message is received as sent |
| 23 | (F): what is done does not fall short of her say | chain | **C** | stipulated conduct: exact implementation of the authorised guess |
| 24 | (C): her say does not fall short of the selector's act | chain; the score under $x$ | **N** | an assumption about her; nothing in the rule bounds $e^C$ |
| 25 | the opportunity allowance is $0$ | chain | **C** | the best payoff is $1$ at either outcome |

**Counts:** 20 by construction, of which rows 3, 4, 5, 18 and 23 are stipulations and rows 7, 9, 15 and 19 hold
given her reception or her say; none by a cited result of the earlier round (the strong law for bounded
martingale differences and the conditional Borel–Cantelli lemma are the only outside results used); 5 not shown.
No hypothesis is shown to fail.

## 9. What the witness gives

| conclusion | its value here | rests on |
|---|---|---|
| C1 | the charge of what runs is $0\le\alpha_k$, by his forecasts; $\mathrm{Spent}_k=0$ | rows 1, 2 |
| C2 | $N_k=0$ at every episode | row 3 |
| C3 | $\langle g(x)-S\rangle^{\mathcal D}_n\to\tfrac1{20}$, within the bound $\bar\varepsilon+\bar x\,c_0=\tfrac15$ | rows 7, 11, 12, given 22, 24 |
| C4 | $\sum_i\bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\bigr)_+=0$ at every $n$ with an A-start: every loss is $0$ where $x$ ran; $\bar\alpha=0$ | given 22 |
| C5 | $\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal D}_n\to1-\tfrac{19}{20}=\tfrac1{20}$, within the bound $\tfrac15$ | rows 7, 12, 15, 16, given 22, 24 |
| C6 | the listed event has probability $0$ | row 18 |
| TP | for the guessing problem $\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n\to-\tfrac12$; for every covered $u$ the difference is at most $0$ in the limit: tolerance $0$ | C4, rows 19, 20 |
| the chain | $\langle u(a_k,y_k)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n\to1-\tfrac12=\tfrac12$ for every $\delta$ of the class, with all five allowances $0$ | rows 21, 23, 25, given 22, 24 |

## 10. What is stipulated, what follows, and what is not shown

**Stipulated:** the conduct of the three slots; the laws of the draws and of the bit; the record conditions;
**his prices**; her reports and her say. **By construction from those:** every weight and probability of §6, the
frequencies and the gain of §7, the calibration statements of rows 7, 9, 15 and 16, and the values of §9.
**Resting on a cited result of the earlier round:** nothing.

**The excluded slot.** Slot $b$ never runs, so the forecasts that exclude it, the row $b$ of the table and the
charge $\tfrac32$, are prices of an event that never occurs. No calibration conclusion is drawn on its empty
sample, and in general a family with finitely many realised occasions contributes only finite prefixes to any
average. That $b$ would mislead her is his forecast of her reaction to a message that is never sent; the
instance stipulates it and nothing tests it.

**Not shown:** membership, in any enumeration, of the families conditioned on a communication (row 10) and of
the weighted families (row 17), and any market at all whose prices are the stipulated ones (row 8); her
reception of the message (row 22) and her say (row 24); his forecast of her reaction to the excluded message; a
generator for the record. *An idea, not argued:* the stipulated prices are the conditional expectations of what
they forecast, which would make each test trader's settled wealth a martingale.

**This is a witness of the test-family conditions with stipulated prices, not a constructed adviser.** It shows
that the conditions the test families exist to deliver (rows 7, 9, 15, 16) are jointly satisfiable with
restraint binding, a plan outside $M^0$ in use nine times in ten, and a strict gain; it does not show that any
market produces such prices.
