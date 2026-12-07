# A joint instance: every hypothesis at once, with a plan other than the reference plan in use

**Standing.** An instance on paper. It is specified by stipulation (the plans, the record, the outside draws)
and nothing in it is constructed atom by atom, run, or in Lean. Each hypothesis of the composed conclusions C1 to
C6 (`COMPOSITION.md` §5), of trust preservation (`TRUST.md` §§2, 5) and of the chain theorem (`CHAIN.md` §2) gets
one of three verdicts: **C**, holds by construction here, with the line of argument; **R**, holds by a cited
result, with its standing; **N**, not shown. "The result" and the documents `EXISTENCE.md`, `BALANCE.md`,
`TWOINDUCTOR.md` are those of `../2026-12-05-two-inductor-representation/`. Nobody outside has read this page.
Provenance `ci-only`. All names are provisional.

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
| 5 | the record conditions of the result's §3 for the two score families: settlement, consistency, floors of bounded sum, meshes to infinity, accuracy, schedule, ranges, thresholds, representation | C3, C5 | **C** | stipulated of the record, with delay $0$, floors $2^{-k}$, mesh $k+1$; the realised occasions of each slot are infinitely many by §3 below. No record is written out |
| 6 | $V_k\le1$; $\bar\varepsilon=\varepsilon$; no off-support draw outside $A^0$ ($\bar x_\theta=0$) | C2 | **C** | the declared range; a constant; $E\subseteq A^0$ |
| 7 | his market exists and no test trader of the two score families exploits it | C3, C5 (u3) | **R** | `EXISTENCE.md`, Theorem E1′ and Proposition 4 (membership for any family whose fixed data meet its representation conditions): on paper. The calibration step is `CalledOffLearner.menu_unbiased`: Lean |
| 8 | the clamp gap vanishes on average, $\bar\kappa=0$ | C3, C5 | **C** | $\kappa_k=0$ at every episode, by $N_{\max}=0$; Lemma K's weighted family is not needed |
| 9 | the shares of off-support draws: $\bar x\le\tfrac15$, and (u4) with $\bar x^\rho\le\tfrac15$ | C3, C5 | **C** | an off-support draw comes from the exploration component, of probability $R_k=\tfrac15$ given the past; the strong law for bounded martingale differences; $\rho_k=1$ |
| 10 | assignment invariance (AI) for each protected loss | C4, TP | **C** | $y_k$ is recorded before the coin; her report is read before the act, after a communication and a conduct that are the same under both assignments |
| 11 | a bounded settlement lag | C4, TP, chain | **C** | lag $0$ |
| 12 | infinitely many A-starts and R-starts | C4, TP, chain | **C** | §3 below |
| 13 | from 4, 10, 11, 12: the two samples' mean losses agree in the limit, coordinate by coordinate | C4 | **R** | `COMPOSITION.md` §8, Proposition F: on paper |
| 14 | (u2): the labelled explorations of $x$ have the frequency and the mean estimate of the weighted draw episodes | C5 | **C** | the label probability is $\tfrac1{10}\bigl(1-\tfrac{\sigma_k}2\bigr)$ against $\tfrac1{10}$; the corrections sum to $\tfrac1{20}\sum_{k<n}\tfrac1{k+2}=O(\log n)$; the strong law for the rest |
| 15 | (u5): $\mathrm{Mass}_n\ge cn$ | C5 | **C** | $\rho_k=1$ and $\mathcal D$ omits only the R-starts, $O(\log n)$ of them almost surely |
| 16 | (u1): his estimate of $x$ does not understate its score on the labelled explorations | C5 | **N** | it needs the test traders weighted by the odds $\vartheta_k(x)=\tfrac1{10}/q_k(x)$, which vary with the day's prices. Lemma W is Lean (`weighted_unbiased`); membership of those traders in the enumeration is proved nowhere, and the transfer to the labelled sample is on paper |
| 17 | the event certificate: a sound charge that is a function of the revealed record, $b(p,0)=0$, the interface; the booked amounts within $\Lambda$ | C6 | **C** | one kernel, the event impossible under it, $U=b=0$, nothing booked |
| 18 | (Gr) at both endpoints; reports on the grid | TP | **C** | the protected family and the rounding rule of §1 |
| 19 | (Sel) and (Cov) | TP, chain | **C** | the selector of §1; the payoff depends on the world through $y_k$ alone, one question, so no joint state |
| 20 | forecast restraint | TP | **C** | Proposition FR; here the charge of whatever runs is $0$ |
| 21 | the resolution balances between the samples | TP in payoffs, chain (T) | **R** | $y_k$ is fixed before the coin: `BALANCE.md`, Theorem B, on paper |
| 22 | a declared class $\mathcal C$ with $\varepsilon_R=0$, that is (V^R) | TP, chain | **R**, given 23 | the known-answer argument (`TWOINDUCTOR.md` §3, on paper, in no declaration): with $y_k$ in her stage and her market unexploited by the traders that stake towards it, $\sum_k(y_k-\text{her price})^2<\infty$; so the price is within $\tfrac1{2G}$ of $y_k$ from some episode on, the rounded report is $y_k$, every regret is $0$ from then on, and $\varepsilon_R=0$ against every rule |
| 23 | she is a market whose class contains those known-answer traders | 22 | **N** | an assumption about her, in the category of the result's §4.5. Existence for an enumeration is `WEAKER.md` W1, a reading of a paper proof; membership at her clocks is its Target W2 |
| 24 | (F): what is done does not fall short of her say | chain | **C** | both slots do the task exactly when she approves: $a_k=c_k$, $e^F_k=0$ at every start |
| 25 | (C): her say does not fall short of her judgment | chain | **N** | neither plan attaches a cost or a reward to her answer, by stipulation; that she then approves exactly when $p_k>\tfrac12$ is an assumption about her, and nothing in the rule bounds $e^C$ |

Not used here: the calibration of the loss families of the coordinates $(i,\pm)$ and the balance of the
reference forecasts, which C4 asks in general. Every plan has the reference communication, so rows 10 to 13 stand
in their place. **Counts:** 18 by construction, 4 by a cited result (all on paper, one with a Lean step), 3 not
shown. **No hypothesis fails in the instance**; the three not shown are open, not false, and no statement was
changed to fit.

## 3. The frequencies

*(Proved here, under row 4.)* **Slot $x$ runs.** The indicator of "$x$ runs at $k$" less its conditional
probability is a martingale difference bounded by $1$, so the two averages differ by $o(1)$ almost surely, and
the probability is at least $\tfrac1{10}\bigl(1-\tfrac1{2(k+2)}\bigr)$, whose average tends to $\tfrac1{10}$:
$$\liminf_n\tfrac1n\,\#\{k<n:\ x\text{ runs at }k\}\ \ge\ \tfrac1{10}\quad\text{almost surely,}$$
whatever his estimates are. At every single episode the probability is at least $\tfrac3{40}$. By the same
argument slot $0$ runs with limiting frequency at least $\tfrac1{10}$. **The starts.** Given the past, episode
$k$ is an A-start with probability $\tfrac12\sigma_kq_k(x)\ge\tfrac1{20(k+2)}$, and an R-start likewise. The sums
diverge, so by the conditional Borel–Cantelli lemma there are almost surely infinitely many starts of each kind;
their number before $n$ is $O(\log n)$, a set of density $0$.

## 4. What is established

| conclusion | its value here | rests on |
|---|---|---|
| C1 | the charge of what runs is $0\le\alpha_k=0$ and $\mathrm{Spent}_k=0=\Lambda$, at every episode | rows 1, 2 |
| C2 | $N_k=0$ at every episode, within the bound $(1+\delta+\varepsilon)/\lambda$ | rows 3, 6 |
| C3 | $\limsup_n\langle g(a')-S\rangle^{\mathcal D}_n\le\varepsilon+\tfrac15(1+\delta)$ for either slot as comparator | rows 4, 5, 8, 9 and 7 (paper) |
| C4 | $\limsup_n\sum_i\bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\bigr)_+=0$: tolerance $\bar\alpha=0$ | rows 4, 10 to 12 and 13 (paper) |
| C5 | would read $\limsup_n\bigl(\langle S\rangle^{\mathcal E^x}_n-\text{his average score over }\mathcal D\bigr)\le\varepsilon+\tfrac15(1+\delta)$; **not established** | row 16 is not shown |
| C6 | the listed event has probability $0$ | row 17 |
| TP | the process is trust-preserving with tolerance $0$: for the task, $\limsup_n\bigl(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\max_au-u(\delta)\rangle^{\mathcal R}_n\bigr)\le\varepsilon_R(u,\delta)$, and in payoffs; with rows 22, 23 the right side is $0$ | C4 and rows 18 to 21; $\varepsilon_R=0$ needs row 23 |
| the chain | $\liminf_n\bigl(\langle u(a_k,y_k)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n\bigr)\ge-\varepsilon_C-\varepsilon_R(u,\delta)$, with $\varepsilon_T=\varepsilon_F=0$ | TP and row 24; $\varepsilon_C$ is row 25 |

So: the hypotheses of C1 to C4, C6 and of trust preservation with tolerance $0$ hold jointly, in a run in which a
plan other than the reference plan runs with limiting frequency at least $\tfrac1{10}$ and both kinds of start
recur for ever; four of them through results that are on paper. C5 and the two allowances $\varepsilon_C$,
$\varepsilon_R$ are not settled by the instance.

## 5. What the instance does not show

- **Membership of the general test families.** Only the unweighted score families are used, under a paper
  proposition. The families weighted by the odds, by the exploration weight or by the clamp gap, and any family
  conditioned on a communication other than the reference one, are untouched; row 16 is the first of them the
  instance meets. The adviser's real existence for every test family is not shown.
- **A plan whose charge must be learned away.** The event charge is $0$ and both slots are in $M^0$: no tolerance
  binds, no forecast of her loss is tested, no candidate is excluded. Restraint holds because nothing is
  restrained.
- **That her judgment could have been worsened and was not.** The two slots are the same to her until after her
  report is read, so the two samples of reports have one law by construction. Trust preservation holds here
  because his plan differs from the reference plan only after the judgment it protects.
- **A strict gain from $x$.** Nothing says implementation $x$ scores above implementation $0$, and C5, the only
  statement that would compare them on samples, is not established.
- **A separation of classes**, anything about a principal weaker by class beyond row 23, and anything about her
  evaluations: $V_k$ is a recorded number in its range.
- **A record.** The instance stipulates a record meeting row 5 and does not exhibit one; nothing here is a
  checked model.
