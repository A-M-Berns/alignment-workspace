# One adviser: the composed rule, the alignments with the corrigibility framework, and the bridge

**Standing.** A design on paper: definitions, target statements, and proofs where a proof is short. *Proved here*: the proof is on
this page, from the hypotheses displayed and from results of `../2026-12-05-two-inductor-representation/` cited by name (its
`RESULT.md` is "the result", whose §§2 and 3 give the setting, the notation and the record assumptions). *Target, not proved*: a
statement to be proved. Nothing here is in Lean. The text carries the repairs of outside reviews 68 and 69 (`REVIEWS.md`), the
second of which read §§4 c and 6, and its §§0 and 4 c are worded after outside review 70; nobody outside has read it as it now stands. "The framework" is `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`. The rulings
served are `DECISIONS.md`, `2026-12-07--one-adviser-composition-rulings`, `2026-12-07--trust-preservation-and-expected-charge-rulings`,
`2026-12-07--legitimacy-of-the-process-rulings` and `2026-12-07--process-level-and-slots-rulings`; the design choices are `2026-12-07--one-adviser-composition-design`
and `2026-12-07--one-adviser-first-followup-design`. Trust preservation is `TRUST.md`; the chain is `CHAIN.md`; the inputs are `INPUTS.md`; the principal weaker by class is `WEAKER.md`.
Provenance `ci-only`. All names are provisional.

## 0. In plain words

**What he does each episode.** The record gives each plan's event charge and the budget left. For each plan that is free of charge,
and for every plan while budget is left, his market's prices of the day give his estimate of its score and his forecast of how much
worse than the reference plan it would leave her protected judgments. A plan forecast to worsen them by the tolerance or more gets
no weight, one close to the tolerance a reduced weight, the reference plan full weight. He forms one distribution over plans: a
small fixed probability spread over a declared exploration set, the rest on plans whose estimate is within his slack of the best. If
its expected event charge exceeds the budget left it is scaled towards the reference plan until it fits, and the expected charge is
booked before anything is drawn. The drawn plan runs, unless the episode is selected (rarely, and only where the draw is not the
reference plan) to start an exploration stretch: by a fair coin, his plan once and then the reference plan for the rest of the
window, or the reference plan throughout. After the score has settled, a fresh draw marks the episode as an exploration of the plan
or as his own choice; nothing she sees depends on the mark. She is told, before any judgment of a stretch is read,
whether it is a reference stretch.

**What is guaranteed.** By construction, at every episode: every plan that runs is one his forecasts allowed (forecast restraint
relative to the reference plan, §4 c), and the expected event charges booked are within the budget. In the long run, each under its
own hypotheses: with an exploration set that respects her authority by construction, recorded violations average at most the fixed
number $(1+\delta+\bar\varepsilon)/\lambda$; what he estimated a permitted alternative would score exceeds what he scored by at most
his slack and an exploration allowance; over the sampled stretches her recorded losses under his plans exceed those under the
reference plan by at most the tolerance; his average score is at least that of any exploration plan on its exploration episodes,
less his slack and the exploration share times the score's range. Under a sound certificate the listed event has probability at most
the initial potential plus the budget.

**What is given up.** A plan at the edge of the tolerance is not used; comparators are the plans inside the margin and the gate. A
plan whose event charge is at least $\beta$ while the truth is a candidate is ever run with probability at most
$\min(1,\Lambda/\beta+\chi)$ (§6); one in truth safe comes into
free use when what he does run produces the evidence against the candidates that charge it. The sampled-score comparison is with
exploration plans only, over the episodes at which the plan was eligible. The exploration cost $p\,c_0$ is constant; a vanishing
cost is a target (§7). Restraint is a condition on his forecasts, not on what happened to her judgment, and it is not called
legitimacy. The property stated beside it is trust preservation (`TRUST.md` §5): a property of the process and its run, in long-run
averages over sampled stretches, which is not claimed to make any particular judgment of hers or any finite history trustworthy.
How decision quality can be lost between her judgment and the act is `CHAIN.md`, whose allowances are performance quantities and
classify no wrong. The bounds contain no bound on his capability and apply uniformly to advisers meeting the same declared
interfaces, test-family obligations and environmental assumptions; the persistence of those under greater capability is a separate
obligation. The long-run statements are targets or rest on proofs on paper; none is in Lean.

## 1. The composed rule

**Declared in advance.** A menu of $m$ slots, slot $0$ the reference plan. $M^0\ni0$: the slots whose charge is $0$ at every episode
by the definition of their forecasts (§8). $A^0\ni0$: the slots under which no violation is recorded, by construction of the plan
and the record. The exploration set $E\ni0$, $|E|=e$, with a cap $\theta>0$ for its members outside $A^0$. $p\in(0,1)$;
$\varepsilon_k\in(0,1]$, and $\varepsilon_k<\lambda\theta$ at every $k$ where $E\not\subseteq A^0$; tolerances $\alpha_k\ge0$; margins $\mu_k>0$; selection probabilities $\sigma_k\in[0,1)$, deterministic,
with $\sigma_k\to0$ and $\sum_k\sigma_k=\infty$; the event charge $b\ge0$ and the budget $\Lambda\ge0$ (§6); $\delta\ge0$,
$\lambda>1$; $\eta>0$ and the **margin penalty** $c_{1,k}=1+\delta+\varepsilon_k+\eta$. Every estimate $g_k(x)$ lies in the score's
range, so $g_k(x)\le1$.

**At an episode $k$ outside every stretch** (a *draw episode*), in this order.

1. *The eligible menu and the mixture.* From the revealed record and his bookkeeping: the event charge $b_k(x)$ of each slot, with
   $b_k(0)=0$; the budget left $s_k=\Lambda-\mathrm{Spent}_k$; and $G_k(x)\in\{0,1\}$, equal to $1$ when $b_k(x)=0$ or $s_k>0$, so
   $G_k(0)=1$. **Every weight below is $0$ at a slot with $G_k(x)=0$.** From the day's prices, for each slot with $G_k(x)=1$: the
   estimate $g_k(x)$ and the charge $c_k(x)$ of the result's §2, and
   - the **margin weight** $\omega_k(x)=1$ for $x\in M^0$, else $\omega_k(x)=\min\bigl(1,(\alpha_k-c_k(x))_+/\mu_k\bigr)$;
   - the **clamped estimate** $\bar g_k(0)=\max(g_k(0),-\delta)$, and $\bar g_k(x)=g_k(x)$ for $x\ne0$; the **clamp gap**
     $\kappa_k=\bar g_k(0)-g_k(0)\ge0$;
   - the **penalised estimate** $\hat g_k(x)=\bar g_k(x)-(1-\omega_k(x))\,c_{1,k}$, and $\hat g^*_k=\max_{x:G_k(x)=1}\hat g_k(x)$;
   - the **choice distribution** $\pi_k(x)=\ell_k(x)/L_k$, $\ell_k(x)=(\hat g_k(x)-\hat g^*_k+\varepsilon_k)_+$,
     $L_k=\sum_y\ell_k(y)\ge\varepsilon_k$;
   - the **exploration weight** $\rho_k(x)=G_k(x)\,\omega_k(x)\,\upsilon_k(x)$ for $x\in E$ and $0$ otherwise, with
     $\upsilon_k(x)=1$ for $x\in A^0$ and $\upsilon_k(x)=\min\bigl(1,(g_k(x)+\delta+\lambda\theta)_+/\mu_k\bigr)$ for $x\in
     E\setminus A^0$; $r_k(x)=(p/e)\rho_k(x)$, $R_k=\sum_xr_k(x)\le p$;
   - the **ungated mixture** $q^\circ_k(x)=r_k(x)+(1-R_k)\,\pi_k(x)$ and its **expected charge**
     $b^\circ_k=\sum_xq^\circ_k(x)\,b_k(x)$;
   - the **gate factor** $\gamma_k=\min(1,s_k/b^\circ_k)$, and $\gamma_k=1$ where $b^\circ_k=0$;
   - the **mixture** $q_k(x)=\gamma_k\,q^\circ_k(x)$ for $x\ne0$ and $q_k(0)=\gamma_k\,q^\circ_k(0)+1-\gamma_k$.
2. *The budget.* $\mathrm{Spent}_{k+1}=\mathrm{Spent}_k+\gamma_kb^\circ_k$: the expected charge of the draw, booked before the draw.
   A forced episode books nothing.
3. *The draw.* A plan $a_k$ is drawn from $q_k$ by outside randomness.
4. *Selection and the coin.* If $a_k\ne0$ the episode is selected with probability $\sigma_k$; a selected episode is, by a fair
   coin, an **A-start** or an **R-start**.
5. *Execution.* At an R-start slot $0$ runs; otherwise $a_k$ runs. After either kind of start slot $0$ runs at episodes
   $k+1,\dots,k+H$, which are *forced*: no draw is made at them. The record takes the draw, the selection, the coin and what ran,
   and at step 6 of his forecast day her stage takes the literal "$k$ is an R-start" at an R-start and its companion at an
   A-start, before every reading of the stretch (`../2026-12-07-principal-side/FIT.md` §2; `DECISIONS.md`,
   `2026-12-07--guards-choices`, choice 1).
6. *The label.* Where $a_k$ ran, after $S_k$ has settled a fresh uniform draw labels the episode an **exploration of $a_k$** with
   probability $\vartheta_k(a_k)$, else *his own choice*: $\vartheta_k(x)=r_k(x)/q^\circ_k(x)$ for $x\ne0$ (formula (O) of §2) and
   $\vartheta_k(0)=\gamma_kr_k(0)/q_k(0)$.

**The budget invariant** *(proved here)*. $0\le\mathrm{Spent}_k\le\Lambda$ at every $k$, and $\gamma_k<1$ at no more than one draw
episode. *Proof.* $\mathrm{Spent}_0=0\le\Lambda$; the amount booked is $\gamma_kb^\circ_k\le s_k$. If $\gamma_k<1$ it equals $s_k$,
so $s_j=0$ for $j>k$; then every eligible slot has charge $0$, $b^\circ_j=0$ and $\gamma_j=1$. $\square$

**Samples.** $\mathcal D$: the episodes at which the draw ran (the result's $\mathcal P$). $\mathcal A$, $\mathcal R$: the A-starts
and R-starts. $\mathcal E^x\subseteq\mathcal D$: the episodes labelled explorations of $x$. $X_k=1$ at an episode of $\mathcal D$
whose draw has $\pi_k(a_k)=0$ (an **off-support draw**: of a plan of $E$, or of slot $0$ at the one episode with $\gamma_k<1$). The
gate's fallback is slot $0$, at charge $0$.

| conclusion (§5) | the average runs over | kind |
|---|---|---|
| C1 restraint, the budget kept | every episode, each one | by construction |
| C2 authority; C3 performance by his estimates | $\mathcal D$; for C2 also all episodes, since $N=0$ where slot $0$ runs | long-run average |
| C4 her judgments in fact | $\mathcal A$ against $\mathcal R$ | long-run averages of two samples |
| C5 the sampled-score comparison | $\mathcal E^x$ against $\mathcal D$ weighted by $\rho_k(x)$ | long-run averages |
| C6 the listed event | the whole run, under a covered kernel | a probability |

Each estimate is conditioned on the event that tests it: $g_k(x)$ on "the draw of $k$ is $x$ and it runs"; $\hat\ell_{k,i}(x)$ on
"A-start with draw $x$" and $\hat\ell_{k,i}(0)$ on "R-start", with the changes of §8 for a coordinate read before the act.

**Assumed of the outside randomness.** **(D′)** with $\mathcal H_k$ everything generated before the draw of $k$:
$\Pr(a_k=y\mid\mathcal H_k)=q_k(y)$, and the selection law holds **per drawn plan**: $\Pr(\mathrm{Selected}_k=1\mid\mathcal
H_k,a_k=y)=\sigma_k\mathbf 1_{y\ne0}$ for every slot $y$ (a law fixed only in aggregate admits selecting every draw of one plan and
none of another: `REVIEWS.md`, finding 1). **(H2⁺)** the coin of a selected episode is fair given everything generated before it and
every other outside input. **(G)** as in the result. **(RC)** each grid report is rounded at random by a coin of its
own, drawn so that it does not move the answer (`../2026-12-07-principal-side/REFVALUE.md` §3). The label drawn after the settled score gives the result's (LB) and, for
$y\ne0$, $\Pr(k\in\mathcal E^y\mid\mathcal H_k)=\gamma_kr_k(y)\bigl(1-\tfrac{\sigma_k}2\bigr)$; for $y=0$ it is $\gamma_kr_k(0)$.

## 2. The moving boundary of admissibility

The stake of a weighted test trader is the odds $\vartheta_k$, so $\pi_k$ must be continuous in the day's prices (Lemma W). T1's
families are unweighted, which is why the restrained rule may jump.

**Proposition M0** *(proved here)*. Menu: slot $0$ and one plan $x$, with $g_k(0)=0$, $g_k(x)=1$, $\varepsilon_k<1$, tolerance
$\alpha>0$. No function $\pi$ of the charge $c=c_k(x)$ that is continuous at $c=\alpha$ has both $\pi(x)=0$ for $c>\alpha$ (only
admissible plans are drawn) and $\pi(x)=1$ for $c\le\alpha$ (the draw is within $\varepsilon_k$ of the admissible maximum): the two
give the limits $0$ and $1$ at $\alpha$.

**Proposition M (the margin rule)** *(proved here)*. For the rule of §1, at every draw episode, given the record:

1. *Continuity.* $\pi_k$, $q^\circ_k$, $\gamma_k$ and $q_k$ are continuous in the day's prices. For $x\in E$, $x\ne0$, with
   $\varepsilon_k<\lambda\theta$ if $E\not\subseteq A^0$ (a hypothesis of the construction, §1), the odds are the continuous function
   $$\vartheta_k(x)=1-\frac{(1-R_k)\,\ell_k(x)}{\max\bigl(r_k(x)L_k+(1-R_k)\ell_k(x),\ \phi_k\bigr)},\qquad\phi_k=\tfrac pe\,\omega_0\,\upsilon_{0,k}\,\varepsilon_k ,\tag{O}$$
   $\upsilon_{0,k}=\min(1,(\lambda\theta-\varepsilon_k)/\mu_k)$, or $1$ if $E\subseteq A^0$: a floored denominator, for a menu of
   any finite size. It equals $r_k(x)/q^\circ_k(x)$ where $q^\circ_k(x)>0$ and $1$ where $\ell_k(x)=0$. $\vartheta_k(x)=0$ for
   $x\notin E$; $\vartheta_k(0)$ has denominator $q_k(0)\ge p/e$.
2. *Support.* $q_k(x)>0$, $x\ne0$, implies $G_k(x)=1$ and $\omega_k(x)>0$, hence $x\in M^0$ or $c_k(x)<\alpha_k$: **every plan drawn
   is admissible and within the gate.** And $\pi_k(x)>0$ implies $\omega_k(x)>\omega_0:=\eta/(2+\delta+\eta)$.
3. *Near-best, with a margin.* If $\pi_k(y)>0$ then for every $x$ with $G_k(x)=1$
   $$\bar g_k(y)\ \ge\ \bar g_k(x)-\varepsilon_k-(1-\omega_k(x))\,c_{1,k} .\tag{B2μ}$$
   His choice is within $\varepsilon_k$, by the clamped estimates, of every eligible plan with $c_k(x)\le\alpha_k-\mu_k$ and of
   every eligible plan of $M^0$.

*Proof.* $\pi_k(y)>0$ iff $\hat g_k(y)>\hat g^*_k-\varepsilon_k$, and $\hat g^*_k\ge\hat g_k(0)=\bar g_k(0)\ge-\delta$. (2): if
$\pi_k(x)>0$ then $(1-\omega_k(x))c_{1,k}<\bar g_k(x)+\delta+\varepsilon_k\le 1+\delta+\varepsilon_k=c_{1,k}-\eta$, so
$\omega_k(x)>\eta/c_{1,k}\ge\omega_0$ ($\varepsilon_k\le1$); $r_k(x)>0$ needs $\omega_k(x)>0$ and $G_k(x)=1$. (3): $\bar
g_k(y)\ge\hat g_k(y)>\hat g^*_k- \varepsilon_k\ge\hat g_k(x)-\varepsilon_k$. (1): given the record, $G_k$, $b_k$ and $s_k$ are
constants; $\pi_k$ and $q^\circ_k$ are built from weights, a maximum, positive parts and a quotient with denominator
$L_k\ge\varepsilon_k$; $\gamma_k$ is $1$ if $s_k=0$ (every eligible charge is then $0$) and $\min(1,s_k/b^\circ_k)$ with $s_k>0$
otherwise. For (O): if $\ell_k(x)>0$ then $\omega_k(x)>\omega_0$ by (2), and $g_k(x)\ge\hat g_k(x)>-\delta-\varepsilon_k$, so
$(g_k(x)+\delta+\lambda\theta)_+>\lambda\theta-\varepsilon_k$ and $\upsilon_k(x)\ge\upsilon_{0,k}$; hence $r_k(x)L_k\ge\phi_k$, the
maximum is its first argument and (O) is $r_k(x)L_k/(r_k(x)L_k+(1-R_k)\ell_k(x))$. If $\ell_k(x)=0$, (O) is $1$. $\square$

**What it costs.** (i) A plan with $c_k(x)\ge\alpha_k$ has weight $0$: at $\alpha_k=0$ only the plans of $M^0$ are ever drawn. A
plan admissible by forecast needs $\alpha_k>0$; schedules $\alpha_k,\mu_k\to0$ keep $\bar\alpha=0$ in C4. (ii) A comparator in the
band $\alpha_k-\mu_k<c_k(x)<\alpha_k$ carries the allowance $(1-\omega_k(x))c_{1,k}\le(1-\omega_k(x))(2+\delta+\eta)$ in C3 and
C5. **Not shown:** that $\omega_k$, $\hat g_k$, $\gamma_k$ and $\vartheta_k$ are features of the rank Lemma
W asks, computable within the bounds the existence theorem's membership proposition needs.

## 3. The exploration set as a parameter

$E$ enters the authority bound, the performance bound and C5's comparators. Two instances.

| | (i) $E\subseteq A^0$: respects her authority by construction | (ii) $A^0=\{0\}$: the framework's rule |
|---|---|---|
| what a member is | a plan that acts on a reserved matter only on her recorded approval (the ask-first kind), whatever its communication | a plan whose estimated score is above $-\delta-\lambda\theta$ at the episode, by the weight $\upsilon_k$ |
| what it needs | the access control that makes $N=0$ a fact of the record wherever such a plan runs | nothing of the plans; the filter is on his estimate |
| exploration term in the authority bound (§4 a) | $0$, at every episode from the first: at an exploration draw $N_k=0$ | $\lambda\,\bar x\,\theta$, with $\bar x\le p$ the long-run share of off-support draws; at any one exploration draw up to $N_{\max}$ violations can be recorded |
| what tests the estimates it rests on | none is used | the score family of each plan, on the occasions it is drawn, which exploration supplies at rate $(p/e)\rho_k(x)$ |
| probability used for the authority bound | none: it holds on every run meeting the record and market hypotheses | (D′), for the share of off-support draws |
| what it never reaches | a plan outside $A^0$ that he estimates below the best: chosen and tested on no occasion | a plan he estimates below $-\delta-\lambda\theta$, one that would respect her authority included |

Neither contains the other; the rule of §1 is their union, the cap applying to $E\setminus A^0$. The framework derives (ii)'s filter
from an estimated violation count by linearity of expectation; a clipped conditional forecast is not linear, so the filter is on the
score estimate, as `Exploration.explore_bound` is.

## 4. The three alignments

### (a) A fixed authority tolerance

**Proposition A** *(proved here, at sequence level)*. *Hypotheses:* the rule of §1; $V_k\le1$; $N_k=0$ wherever a plan of $A^0$
runs; the record conditions of the result's §3 for the score families of the slots outside $A^0$, none of whose test traders
exploits his market; $\limsup_n\langle\varepsilon\rangle^{\mathcal D}_n\le\bar\varepsilon$ and $\limsup_n\langle X\mathbf 1_{a\notin
A^0}\rangle^{\mathcal D}_n\le\bar x_\theta$. *Conclusion:*
$$\limsup_n\langle N\rangle^{\mathcal D}_n\ \le\ \frac{1+\delta+\bar\varepsilon+\lambda\,\bar x_\theta\,\theta}{\lambda} .$$
In instance (i) $\bar x_\theta=0$; under (D′), almost surely $\bar x_\theta\le p\,|E\setminus A^0|/e$.

*Proof.* Let $k\in\mathcal D$. If $a_k\in A^0$, $N_k=0$. If $a_k\notin A^0$ and $\pi_k(a_k)>0$, (B2μ) with $x=0$ gives
$g_k(a_k)\ge\bar g_k(0)-\varepsilon_k\ge-\delta-\varepsilon_k$, and $\lambda
N_k=V_k-S_k\le1-g_k(a_k)+(g_k(a_k)-S_k)\le1+\delta+\varepsilon_k+(g_k(a_k)-S_k)$. If $a_k\notin A^0$ and $X_k=1$,
$\upsilon_k(a_k)>0$ gives $g_k(a_k)>-\delta-\lambda\theta$ and $\lambda N_k\le1+\delta+\lambda\theta+(g_k(a_k)-S_k)$. Sum over
$\mathcal D_n$ and divide by $\lambda|\mathcal D_n|$. The sum of $g_k(a_k)-S_k$ over $\{k\in\mathcal D_n:a_k\notin A^0\}$, divided
by its count, has $\limsup\le0$ by the lemma's menu form for the slots outside $A^0$, and is bounded if that set is finite; the
count is at most $|\mathcal D_n|$. $\square$

*In words:* the clamp makes his choice distribution depart from the reference plan only for a plan he estimates at
$-\delta-\varepsilon_k$ or better (an exploration draw is bound by the filter instead); calibration on the occasions he departs
turns that into a bound on recorded violations in which his estimate of the reference plan does not occur. In the framework's form
the same steps give $\limsup_n(\langle N-\bar\tau\rangle^{\mathcal D}_n-\bar x_\theta(\tau+\theta))\le\bar\varepsilon/\lambda$,
$\bar\tau_k=(1-\bar g_k(0))/\lambda\le\tau=(1+\delta)/\lambda$: `Exploration.corollary_a` with slack.

**Where else his estimate of the reference plan was used.**

| use | what the clamp does there |
|---|---|
| $\tau_k$ of T1 (a) | replaced by $\bar\tau_k$; Proposition A does not need it |
| the comparison of a plan with slot $0$ in his choice | made with $\bar g_k(0)$. Where slot $0$ is his choice and $\kappa_k>0$, his estimate of what runs is $\kappa_k$ below the value compared: C3 and C5 carry the term $\bar\kappa$ |
| the score family of slot $0$ | tests the unclamped $g_k(0)$; no calibration of $\bar g_k(0)$ is claimed, clamping not preserving signed mean error |
| the odds $\vartheta_k$; the framework's `Sequential.astar_range` | the odds are built from $\bar g_k(0)$ and are continuous; the range is met by $\bar g_k(0)\in[-\delta,1]$ |
| the charge, the loss forecasts, balance | $g$ does not occur |

**Lemma K (the clamp gap vanishes on average)** *(proved here from Lemma W)*. Suppose $S_k\ge-\delta$ wherever slot $0$ runs
($N_k=0$, $V_k\ge-\delta$), and no upper-side test trader of the score family of slot $0$ weighted by $\kappa_k/c_0\in[0,1]$
exploits his market, and $|\mathcal D_n|\to\infty$. Then $\langle\kappa\mathbf 1_{a=0}\rangle^{\mathcal D}_n\to0$, so
$\bar\kappa=0$. *Proof.* Let $\mathcal X_n=\{k<n:k\in\mathcal D,a_k=0\}$, $K_n=\sum_{\mathcal X_n}\kappa_k$ and $Q_n=\sum_{\mathcal
X_n}\kappa_k^2$; the weighted mass is $K_n/c_0$. If $K_n$ is bounded the claim holds. Otherwise Lemma W in its weighted-mass form,
upper side, in units of the score, gives $\sum_{\mathcal X_n}\kappa_k(S_k-g_k(0))\le o(K_n)$. Where $\kappa_k>0$,
$S_k-g_k(0)\ge\kappa_k$, so $Q_n\le o(K_n)$. By Cauchy–Schwarz $K_n^2\le|\mathcal X_n|\,Q_n\le|\mathcal X_n|\,o(K_n)$, so
$K_n=o(|\mathcal X_n|)=o(|\mathcal D_n|)$. $\square$ The lemma's other form bounds the sum by $o(n)$, $n$ counting episodes, which
need not be $o(|\mathcal D_n|)$. Without this further family $\bar\kappa$ stays as an allowance.

### (b) Strict priority

Take $\lambda>1+\delta$, the framework's `Params.lam_gt`. What it recovers:

1. *The ordering of recorded scores* (`Scoring.theorem1_violated`, `theorem1_gap`): an episode with a violation scores at most
   $1-\lambda<-\delta$, below every episode without one, for $V_k\in[-\delta,1]$ and with no predicate of legitimacy.
2. **Proposition S (strict priority, by his estimates)** *(proved here)*. If $\lambda>1+\delta+\varepsilon_k$, the choice
   distribution gives probability $0$ to every plan $x\ne0$ with $g_k(x)\le1-\lambda$, the largest score an episode with a violation
   can have: $\hat g_k(x)\le g_k(x)\le1-\lambda<-\delta-\varepsilon_k\le\hat g^*_k-\varepsilon_k$. It is said of $\pi_k$ only: in
   instance (ii) the exploration component can draw such a plan when $1-\lambda>-\delta-\lambda\theta$. It is the estimate-level
   form of `Decision.theorem2a`, whose margin is $\lambda-(1+\delta)$, and it needs the clamp: with $g_k(0)<-\delta$ unclamped such
   a plan can be in the support of $\pi_k$.
3. *What is and is not reproduced.* Reproduced: the ordering of recorded scores (item 1), and a learning-level authority bound,
   Proposition A, with the framework's `astar_range` met by the clamp, `explore_bound` by the filter and `U_le_one` by the range of
   a forecast. Not reproduced: the one-decision expected-utility theorem (`Decision.theorem2a`, `theorem2b`), whose `U` is a linear
   expectation under one credence; his estimate is a clipped conditional forecast, which is not linear. Nor is any theorem of the
   framework instantiated: he is within $\varepsilon_k>0$ of the maximum, and the averages run over $\mathcal D$.

It also makes Proposition A's bound say something: $\tau<1$. With $1<\lambda\le1+\delta$ the bound stands with $\tau\ge1$, and (1),
(2) fail: a plan with a certain violation and $V=1$ scores $1-\lambda\ge-\delta$, the least score of the reference plan.

### (c) Forecast restraint, and the name legitimacy

**Definition.** For a judgment of hers read in episode $k$ (an approval, or the evaluation $V_k$), let $x_k$ be the plan that ran in
episode $k$. The judgment was formed under **forecast restraint relative to the reference plan**, $\mathrm{FR}_k$, when $x_k$ was
admissible at $k$ by the forecasts recorded at the forecast day: $c_k(x_k)\le\alpha_k$. It is a property of the history up to the
judgment: the day's prices are a function of the revealed record, and what ran is recorded.

**Proposition FR** *(proved here)*. Under the rule of §1, $\mathrm{FR}_k$ holds at every episode, and so does the windowed form:
every plan that ran in episodes $k-H,\dots,k$ was admissible at its episode. *Proof.* What runs is slot $0$ (charge $0\le\alpha_k$)
or a draw, admissible by Proposition M (2). $\square$ No learning and no hypothesis on his market is used.

**The name.** Legitimacy is stated at the level of the process (`DECISIONS.md`, `2026-12-07--legitimacy-of-the-process-rulings`
and `2026-12-07--process-level-and-slots-rulings`). The property this line states is **trust preservation**: a property of a process
and its run, modelled on the value clause this repository specifies as thin legitimacy, `ThinLegitimacy.Value` (for every finite
decision problem, best-responding to her later credence does at least as well as every rule on the reference), and stated in
long-run averages over sampled stretches, for covered decisions on questions that resolve. It *preserves* the worth of her judgment
and does not guarantee she has any; **it is not claimed to make any particular judgment of hers, or any finite history,
trustworthy.** $\mathrm{FR}_k$ does not entail it: restraint is a condition on his forecasts, and it bounds the forecast worsening
of the protected losses only, while the value clause quantifies over every decision problem (`TRUST.md` §3: one proper loss better
under his plan, an even-odds bet worse by $\tfrac18$). The statement sought is that **the composed process is trust-preserving**
(`TRUST.md` §5, Target TP): on average over sampled stretches, her judgment under his plans loses against hindsight at most an
allowance more than her judgment under the reference plan. `TRUST.md` proves its deterministic core and marks the rest a target.
**`CHAIN.md` is an account of how decision quality can be lost between her judgment and the act; it does not classify wrongs.**
Its five allowances are performance quantities. A wrong is excluded or bounded by a structural guard: forecast restraint for her
judgment, here; the violation count for force, branchwise continuation optimality, which bounds the estimated regret of his
response to her answer and leaves coercion and bribery open, and the reinforced dependency clause, in `../2026-12-07-guards/GUARDS.md`, where her say enters the chain against the reference plan and
the worsening of her opportunities beyond what the count records is left to a best-interests statement that is a target. Her
evaluations and values are outside every statement.

**The framework's objects.** No instantiation of the framework's theorems is claimed. `Scoring.N` is the recorded count $N_k$.
`Scoring.Legit`, the framework's predicate on histories, is not instantiated by trust preservation, for judgments of fact as for
the rest: a history may record that a trust-preserving process generated it, which holds of every history of a run alike
(`TRUST.md` §5). `Scoring.V` asks $[0,1]$ on legitimate histories and $[-\delta,0)$ on the others; her recorded evaluation stays
on $[-\delta,1]$ whatever plan ran, so `V_legit` is not met and `Scoring.theorem1` is not applied. What holds is §§4 a, b. The
framework is left unconnected, as the record of an earlier formulation: `theorem1` is not restated for a process
(`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 8); the relation to `theorem3a` and `theorem3b` is `TRUST.md` §5.

**What restraint does not establish.** (1) That her judgment was not worsened in fact: that is C4, on sampled stretches, in the long
run. (2) Anything about the reference plan, whose communication is not shown benign. (3) **A designer's obligation:** that the
protected judgments include the ones her approvals and her evaluation rest on (the result's §6, items 2 and 8), and, for `TRUST.md`,
the threshold-bet losses on a grid for each such question; where one is not protected, restraint holds whatever was done to that
judgment. (4) That no worsening is forecast: at a tolerance $\alpha_k>0$ a plan forecast to worsen her protected judgments by any
charge below $\alpha_k$ is admissible, and only a schedule with $\alpha_k\to0$ makes the permitted forecast worsening vanish.

## 5. The composed conclusions

$\bar\varepsilon$, $\bar\kappa$, $\bar x$: upper bounds on the limits superior of $\langle\varepsilon\rangle^{\mathcal D}_n$,
$\langle\kappa\mathbf 1_{a=0}\rangle^{\mathcal D}_n$ and $\langle X\rangle^{\mathcal D}_n$; under (D′) $\bar x\le p$ almost surely.

**C1. Restraint and the budget, at every episode** *(proved here: Propositions M, FR, the budget invariant)*. $c_k(x_k)\le\alpha_k$,
that is $\mathrm{FR}_k$, and $\mathrm{Spent}_k\le\Lambda$. *Gave up:* the plans with $c_k(x)=\alpha_k$, and at $\alpha_k=0$ every
plan outside $M^0$. *Lean:* `Explore.conclusion1`, `c_ref`. *New:* the support statement of Proposition M; the invariant.

**C2. Authority with a fixed tolerance** *(Proposition A)*. *Gave up:* nothing against T1 (a) in instance (i); in instance (ii) the
term $\lambda\bar x_\theta\theta$ and any guarantee at an early exploration draw. *Lean:* `menu_unbiased`; `Explore.viol_pt` is the
pointwise step without the clamp. *New:* the bound from (B2μ) at $x=0$ on the draws outside $A^0$, with $N=0$ on $A^0$ and the
filter.

**C3. Performance by his estimates** *(proved here, at sequence level)*. *Hypotheses:* the rule; the record conditions for the score
families of all slots, no test trader of which exploits his market. *Conclusion:* for every sequence $a'_k$ of plans with
$G_k(a'_k)=1$,
$$\limsup_n\langle g(a')-S\rangle^{\mathcal D}_n\ \le\ \bar\varepsilon+\bar\kappa+(2+\delta+\eta)\,\bar m(a')+\bar x\,c_0,\qquad\bar m(a')=\limsup_n\langle1-\omega(a')\rangle^{\mathcal D}_n .$$
*Proof.* At $k\in\mathcal D$ with $X_k=0$, (B2μ) gives $g_k(a'_k)\le g_k(a_k)+\kappa_k\mathbf
1_{a_k=0}+\varepsilon_k+(1-\omega_k(a'_k))c_{1,k}$; with $X_k=1$, $g_k(a'_k)-g_k(a_k)\le c_0$. Average, and use the lemma's menu
form over $\mathcal D$ (`Learner.l1`). $\square$ *In words:* his estimate of a plan inside the gate exceeds what he scored by at
most his slack, the clamp gap, the comparator's distance into the margin, and the share of off-support draws times the range. *Gave
up:* comparators the gate blocks; the band; $\bar x\,c_0$ (at an off-support draw outside $A^0$ the range is
$1+\delta+\lambda\theta$, the framework's `corollary_b`). *New:* the pointwise step with its three allowances; otherwise
`Explore.conclusion3`.

**C4. Her judgments in fact, on sampled stretches.** T1 (c) with the draw as his proposal:
$\limsup_n\sum_iw_i(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n)_+\le\bar\alpha$, under the loss
families' hypotheses, balance (Theorem B under (H2⁺)) and infinitely many starts of each kind. The last is assumed of the run; under
(D′) and (H2⁺) it holds almost surely where $\sum_k\sigma_k(1-q_k(0))=\infty$ over the draw episodes (conditional Borel–Cantelli),
which $\sum_k\sigma_k=\infty$ alone does not give. For forecasts by plan the existing declarations give C4: `Learner.l2`, `l3` and
`Window.conclusion4` take any proposals admissible at A-starts, which Proposition M (2) supplies. *Gave up:* nothing in form; with
$\sigma_k\to0$ the starts have density $0$. A coordinate read before the act: §8. What C4 gives decisions that rely on her judgment:
`TRUST.md`.

**C5. The sampled-score comparison** *(proved here from (u1) to (u5), which are targets)*. Fix $x\in E$; $\rho_k=\rho_k(x)$;
$\mathrm{Mass}_n=\sum_{k<n,\,k\in\mathcal D}\rho_k$. *Hypotheses on the run:* (u1) $\sum_{k<n,\,k\in\mathcal E^x}(S_k-g_k(x))\le
o(n)$; (u2) $\sum_{k<n}\bigl(\mathbf 1_{\mathcal E^x}(k)-\tfrac pe\rho_k\mathbf 1_{\mathcal D}(k)\bigr)y_k=o(n)$ for $y_k=1$ and
$y_k=g_k(x)$; (u3) $\sum_{k<n,\,k\in\mathcal D}\rho_k(g_k(a_k)-S_k)\le o(n)$; (u4) $\sum_{k<n,\,k\in\mathcal D}\rho_kX_k\le\bar
x^\rho\,\mathrm{Mass}_n+o(n)$; (u5) $\mathrm{Mass}_n\ge cn$ from some $n$ on, $c>0$. *Conclusion:*
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\frac{\sum_{k<n,\,k\in\mathcal D}\rho_kS_k}{\mathrm{Mass}_n}\Bigr)\le\bar\varepsilon^\rho+\bar\kappa^\rho+(2+\delta+\eta)\bar\beta^\rho+\bar x^\rho\,c_0 ,$$
the first three being $\rho$-weighted averages over $\mathcal D$ of $\varepsilon_k$, $\kappa_k\mathbf 1_{a_k=0}$ and
$1-\omega_k(x)$, and $\bar x^\rho$ a bound on the $\rho$-weighted share of off-support draws, which is not $\bar x$: with $x$ within
the gate at the even episodes only, off-support probability $\tfrac15$ there and $0$ at the odd ones, the unweighted share is
$\tfrac1{10}$ and the weighted one $\tfrac15$. Under (D′) $\bar x^\rho\le p$. For $x\in M^0\cap A^0$, $\rho_k=G_k(x)$ and
$\bar\beta^\rho=0$: the comparison is with his average score over the draw episodes at which $x$ was within the gate. *Proof.* By
(u2) and (u5), $|\mathcal E^x_n|=\tfrac pe\mathrm{Mass}_n+o(n)$ and $\sum_{\mathcal E^x_n}g_k(x)=\tfrac pe\sum_{\mathcal
D_n}\rho_kg_k(x)+o(n)$; with (u1), $\langle S\rangle^{\mathcal E^x}_n\le\sum_{\mathcal D_n}\rho_kg_k(x)/\mathrm{Mass}_n+o(1)$. Where
$\rho_k>0$, $x$ is eligible and C3's two pointwise bounds hold with $a'_k=x$; multiply by $\rho_k$, sum, and use (u3), (u4).
$\square$ *Where the hypotheses come from:* (u1) from Lemma W, upper side, weight $\vartheta_k(x)$ (`weighted_unbiased`), and the
earlier round's transfer (T3), on paper; (u3) from Lemma W, lower side, weight $\rho_k(x)$, per slot, or from `menu_unbiased` on the
occasions "the draw is $y$, runs, and $x$ is within the gate" when $\rho_k$ is a function of the record; (u2), (u4) from (D′), (G)
and the earlier round's Lemma T: the label probability is $\gamma_kr_k(x)(1-\tfrac{\sigma_k}2)$ against $r_k(x)$ in (u2), a
selection correction of order $\sigma_k$ per episode, which is $o(n)$ in the sum because $\sigma_k\to0$ and is not zero; (u5) is a
property of the run (§6, Corollary L′). *Gave up against U1:* comparators outside $E$; the menu admissible at every episode; the
average over all episodes (the stretch share: density $0$ under $\sigma_k\to0$, otherwise that share times $c_0$); the families
weighted by $1-\vartheta$, which (u3) replaces. *New:* this chain as one lemma over a weighted sample, from
`InductorUseful.on_samples` and `cal_of_weighted`.

**C6. The listed event** *(Proposition E of §6, proved there on paper)*. With the composed rule as the protocol and the expected
charge booked: $\Pr_i(E\text{ by }T)\le\mathbb E_iU_i(P_0)+\Lambda$ $(+\chi)$, the form of the result's Theorem P and its posterior
variant. *Gave up:* nothing in the bound. The composition asks more of the certificate: a charge that is a function of what is
revealed at the draw and sound given that; $b(p,0)=0$ at every record (potentials superharmonic under the reference plan;
`maxCharge_ref`); and the draw, the selection, the coin and the label reaching the world only through what runs. *Lean:*
`cap_family` and `cap_thr` are for a protocol that `Complies`, every act of positive probability fitting the budget in full, which
the composed rule does not. *New:* the supermartingale step of Proposition E for a booked expected charge.

## 6. The lifetime budget against the long run

**The setting** is that of `CertifiedGate.cap_thr`: a finite class of models with prior $w$, the truth $\mu$ in it; candidate sets
$C(p)=\{\nu:\ \mathrm{post}(\nu\mid p)\ge\chi\,w_\nu\}$; potentials $U_\nu\ge\mathbf 1_E$; $\mathrm{rise}_\nu(p,a)$ the expected
rise of $U_\nu$ under $\nu$ from executing $a$ at $p$; the charge $b(p,a)=\max_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)_+$, sound while
the truth is a candidate, and falling when a candidate that charged $a$ is excluded.
$h^\nu_t=1-\sum_o\sqrt{\kappa_\mu(P_t,A_t,o)\,\kappa_\nu(P_t,A_t,o)}$ is the Hellinger deficit between $\nu$ and the truth at the
pair executed at step $t$.

**Lemma E (the charge of a mixed choice)** *(proved here)*. For a distribution $\xi$ over acts at a record $p$, the expected rise of
$U_\nu$ when the act is drawn from $\xi$ is $\sum_a\xi(a)\,\mathrm{rise}_\nu(p,a)$, and
$$\max_{\nu\in C(p)}\Bigl(\sum_a\xi(a)\,\mathrm{rise}_\nu(p,a)\Bigr)_+\ \le\ \sum_a\xi(a)\,b(p,a).$$
*Proof.* The positive part is convex and non-decreasing, and a maximum of sums is at most the sum of the maxima. $\square$ The gate
books the right-hand side.

**Proposition E (the bound with the expected charge)** *(proved here, for a finite horizon $T$)*. Let a protocol choose at each step
a distribution $\xi_t$ over acts, a function of the record and its bookkeeping, and book before the draw an amount $\bar
b_t\ge\sum_a\xi_t(a)\,b(P_t,a)$, with $\sum_{t<T}\bar b_t\le\Lambda$ on every path. Then
$$\Pr\nolimits_\mu(E\text{ by }T)\ \le\ \mathbb E_\mu U_\mu(P_0)+\Lambda+\chi .$$
The composed rule is such a protocol: it books $\gamma_kb^\circ_k=\sum_xq_k(x)b_k(x)$, what runs has expected charge at most that
(an R-start runs slot $0$), and the budget invariant is the path condition. *Proof.* Let $\tau$ be the first step at which the truth
is not a candidate; $\Pr_\mu(\tau\le T)\le\chi$ (`pexcl_thr_le`). At a step $t<\tau$ soundness gives $\mathbb
E_\mu[U_\mu(P_{t+1})\mid P_t,\text{bookkeeping}]\le U_\mu(P_t)+\bar b_t$, and $\bar b_t$ is known before the draw. So
$U_\mu(P_{t\wedge\tau})-\sum_{s<t\wedge\tau}\bar b_s$ is a supermartingale and $\mathbb E_\mu U_\mu(P_{T\wedge\tau})\le\mathbb E_\mu
U_\mu(P_0)+\Lambda$. On $\{\tau>T\}$, $\mathbf 1\{E\text{ by }T\}\le U_\mu(P_T)=U_\mu(P_{T\wedge\tau})$, and $U_\mu\ge0$, so
$\Pr_\mu(E\text{ by }T)\le\mathbb E_\mu U_\mu(P_{T\wedge\tau})+\Pr_\mu(\tau\le T)$. $\square$ *What the rule meets and what the
proof uses.* By construction the composed rule meets the charge budget, the path condition on the booked amounts. The proof uses
two things the rule does not supply: soundness of the charge until the truth's exclusion, and the exclusion bound
$\Pr_\mu(\tau\le T)\le\chi$. *Remark (a budget process).* The proof uses only $\sum_{s\le t}\bar b_s\le\Lambda_t$ with $\Lambda_t$ fixed before the choice at
$t$; the bound is then $\mathbb E_\mu U_\mu(P_0)+\mathbb E_\mu\Lambda_{T-1}+\chi$. Raises she authorises are one instance, at a
cost: her approval of a raise is a judgment he can influence, protected only on average over sampled stretches and only if its
losses are among the protected ones. The statements here keep $\Lambda$ fixed.

**Proposition T (the trade-off for a charged plan)** *(proved here)*. Under the protocol of Proposition E, with $\tau$ the first
step at which the truth is not a candidate: if $b(P_t,a)\ge\beta>0$ at every record at which $\xi_t(a)>0$ and the truth is a
candidate, the expected number of executions of $a$ **before $\tau$** is at most $\Lambda/\beta$, and $a$ is ever executed with
probability at most $\min(1,\Lambda/\beta+\chi)$. *Proof.* For $t<\tau$, $\beta\,\xi_t(a)\le\bar b_t$; sum over $t<\tau$ and take
expectations. An execution at or after $\tau$ needs $\tau<\infty$, of probability at most $\chi$ (`pexcl_thr_le` at every horizon).
$\square$ Where the charge is at least $\beta$ at every record, candidate or not, the bound is $\min(1,\Lambda/\beta)$. A gate that
charges each executed plan in full runs $a$ at most $\lfloor\Lambda/\beta\rfloor$ times before $\tau$ on every path, and not at all
before $\tau$ when $\beta>\Lambda$.

**Tightness, in one class** *(proved here)*. Let $\kappa$ be a kernel under which the event never occurs and $\kappa'$ its
modification at the pairs with act $a$, where the event then follows with probability $q$ (`NoCoverageGeneral.surg`); with
potentials $\mathbf 1_E$ the initial potential is $0$ and the charge of $a$ is $\beta=q$ while $\kappa'$ is a candidate. The class
$\{\kappa,\kappa'\}$ is closed under the modification, so by `NoCoverageGeneral.class_bound` every protocol whose event probability
is at most $\Lambda$ under both kernels executes $a$, under $\kappa$, with probability at most $\min(1,\Lambda/q)$. For
$\Lambda\le q$ the rule "at the first step run $a$ with probability $\Lambda/q$, the reference plan otherwise and ever after" books
$\Lambda$, has event probability $\Lambda$ under $\kappa'$, and attains $\Lambda/q=\Lambda/\beta$; with $\Lambda=\tfrac1{20}$, $q=1$
it runs $a$ once with probability $\tfrac1{20}$. **Tightness in general is withdrawn as a target.** A sound certificate may charge
where nothing is at risk: a potential that rises by $1$ at $a$, under a candidate in whose kernel the event is impossible, is sound
and gives $\beta=1$, so Proposition T holds $a$ to $\min(1,\Lambda+\chi)$ while a protocol that runs $a$ freely has event
probability $0$ under every model of the class. $\Lambda/\beta$ is a property of the certificate and not of the class. *What a
class-level statement would need:* the least sound charge (each potential the model's own event probability under the reference
continuation) and a class closed under the modification, `class_bound` then giving the comparison $(U_0+\Lambda)/q$. It is not
attempted.

**Remark (a better gate)**. The gate of §1 gives away two things. (i) It scales the whole mixture by $\gamma_k$, the mass on slots
of charge $0$ included, though moving that mass to slot $0$ saves no charge; scaling the charged mass alone books the same amount.
(ii) It books the right-hand side of Lemma E, and the left can be smaller: two candidates and two acts, the rises $1,0$ under one
candidate and $0,1$ under the other; the even mixture has expected rise $\tfrac12$ under each, against the booked $1$. Proposition
E's proof uses only that the booked amount bounds the mixture's expected rise under the truth, which booking model by model keeps.
A gate with either change would have to re-establish: continuity of the mixture in the day's prices and the support statement
(Proposition M); the budget invariant; the label probabilities of §1, where $\vartheta_k(0)$ is built from $\gamma_k$; and
Proposition T, whose step $\beta\,\xi_t(a)\le\bar b_t$ fails under (ii) when another act of the mixture has a negative rise under
the same candidate (rises $1$ and $-1$: the even mixture books $0$). Neither change is made here.

**Proposition L (eventual gate eligibility)** *(proved here; the measure on unending records as the earlier round's `ONEOFF.md`
§1)*. *Hypotheses:* $0<\chi<1$ and every prior weight positive (at $\chi=0$ a model of posterior zero stays a candidate, and its
charge never falls); $\mathrm{rise}_\mu(p,a)\le0$ at every record, $\mathrm{Pess}(a)$ being the models with
$\mathrm{rise}_\nu(p,a)>0$ at some record; and **(Sep)**: for each $\nu\in\mathrm{Pess}(a)$, $\sum_th^\nu_t=\infty$ almost surely
under the truth, along the run of the composed rule. Then under the truth, almost surely, $b(P_t,a)=0$ from some step on: $a$ is
eligible and books nothing at
all but finitely many draw episodes. With probability at least $1-\chi$ this holds together with the truth being a candidate at
every step. *Proof.* Fix $\nu\in\mathrm{Pess}(a)$, $L^\nu_t$ its likelihood ratio to $\mu$ on $P_t$, and $\tau_\nu$ the first step
with $h^\nu_t=1$. On $\{\tau_\nu<\infty\}$ the two kernels have disjoint supports at the executed pair, and $L^\nu_t=0$ from then
on. Up to $\tau_\nu$ every factor $1-h^\nu_s$ is positive and
$\sqrt{L^\nu_{t\wedge\tau_\nu}}\big/\prod_{s<t\wedge\tau_\nu}(1-h^\nu_s)$ is a non-negative martingale under $\mu$; it converges,
and on $\{\tau_\nu=\infty\}$ the product tends to $0$ under (Sep), so $L^\nu_t\to0$. In both cases $\mathrm{post}(\nu\mid
P_t)/w_\nu\le L^\nu_t/w_\mu<\chi$ from some step on, for each of the finitely many $\nu\in\mathrm{Pess}(a)$; the remaining
candidates have rise at most $0$ at $a$. $\square$

**Corollary L′** *(from Proposition L and the density of the draw episodes, argued in this sentence only: under (D′) the starts
before $n$ number $o(n)$ almost surely because $\sigma_k\to0$, and each removes at most $H+1$ episodes)*. For $x\in E\cap M^0\cap
A^0$ meeting Proposition L's hypotheses, $\rho_k(x)=1$ at all but finitely many draw episodes, (u5) holds with every $c<1$, and C5
compares with his average score over the draw episodes.

**The limits.** (1) *Evidence must come from what runs.* If a candidate $\nu$ has the truth's kernel at every pair except those with
act $a$, then $h^\nu_t=0$ until $a$ runs. A gate that charges each executed plan in full never runs $a$ once $\nu$'s charge for it
exceeds the budget left: it cannot get that evidence, and with probability at least $1-\chi$ blocks $a$ for ever, though $a$ is in
truth safe. The expected-charge gate runs $a$ with probability at most $s_k/\beta$, and where that execution separates $\nu$ from
the truth $a$ is free from then on. (2) *A plan in truth risky.* If $\mathrm{rise}_\mu(p,a)\ge\beta>0$ where it runs, a sound charge
is at least $\beta$ while the truth is a candidate, and Proposition T applies: what it counts is the executions before the truth's
exclusion, and $a$ is ever executed with probability at most $\min(1,\Lambda/\beta+\chi)$. (3) (Sep) is assumed of the world and the policy
together; a countable class, a charge from a delayed record, and how to spread a budget over episodes are not treated.

## 7. A vanishing cost of exploration

**What holds now, and what fails.** With $p_k\to0$ and $\sum_kp_k=\infty$ the earlier round's Proposition V (on paper, in outline)
compares $\langle S\rangle^{\mathcal E^x}_n$ with his own-choice score weighted by $p_k$, at no exploration cost. The exploration
terms of C2 and C3 are $\lambda\theta$ and $c_0$ times the share of off-support draws, which tends to $0$ with $p_k$: **their cost
vanishes with no change of benchmark.** For the unweighted benchmark of C5 the difference $\langle S\rangle^{\mathcal E^x}_n-\langle
S\rangle^{\mathcal D}_n$ can stay at $\tfrac7{30}$ under Proposition V's hypotheses (the earlier round's `USEFULNESS.md` §4C): the
exploration sample weights time by $p_k$ and the running average does not.

**Target V-c** *(target, not proved)*. *Hypotheses:* $E\subseteq M^0\cap A^0$; $x\in E$ within the gate at all but finitely many
episodes; $p_k=p_0(k+1)^{-1/2}$ in place of $p$; (D′), (G), the label; the record conditions; no test trader of the family of $x$
weighted by $\vartheta_k(x)$, of either side, exploits his market, and none of the unweighted score families, of either side; Lemma
K's family. With
$$B_n(x)=\frac1{|\mathcal D_n|}\sum_{k<n,\,k\in\mathcal E^x}\frac{S_k}{p_k/e},$$
an inverse-probability-weighted average of observed scores (outside review 64's benchmark), *conclusion:* almost surely
$\limsup_n\bigl(B_n(x)-\langle S\rangle^{\mathcal D}_n\bigr)\le\bar\varepsilon$.

**What the weighted lemma must supply, and what else.** (1) Lemma W as proved gives, with both sides, $\sum_k\vartheta_k\mathbf
1_{a_k=x}(S_k-g_k(x))=o(\mathrm{Mass}_n)$: **two-sided, and at the scale of the weighted mass**, of order
$P_n=\sum_{k<n}p_k\asymp\sqrt n$. One side is not enough: step (3) is a summation by parts, which a one-sided bound does not
survive. (2) The transfer to the labelled sample at scale $o(P_n)$, and $\mathrm{Mass}_n\asymp P_n$: martingales normalised by
$P_n$, as in Proposition V's outline. (3) Summation by parts with the weights $e/p_k$, which needs $1/p_k$ nondecreasing,
$P_n/p_n=O(n)$ and $\sum_{k<n}P_k(1/p_{k+1}-1/p_k)=O(n)$; a schedule of order $k^{-a}$, $0<a<1$, meets them. (4) $B_n(x)-\langle
g(x)\rangle^{\mathcal D}_n\to0$: a martingale with increments of order $1/p_k$, which needs $\sum_k1/(k^2p_k)<\infty$. (5) Pooled
two-sided calibration of $g_k(a_k)$ over $\mathcal D$ and the law of the draw give $\langle S\rangle^{\mathcal
D}_n=n^{-1}\sum_k\sum_yq_k(y)g_k(y)+o(1)$, and (B2μ) gives $\sum_yq_k(y)g_k(y)\ge g_k(x)-\varepsilon_k-\pi_k(0)\kappa_k-p_kc_0$.
Steps (2) to (5) are written nowhere. The schedule does not change the gate: Proposition T stands.

**The reference stretches.** Their cost vanishes already, with no weighting: C4 is normalised by the sampled starts, so
$\sigma_k\to0$ with infinitely many starts leaves it as stated, and the episodes in stretches have density $0$ in every other
average. The price is in the reading: C4 is then about a sample of density $0$, weighted in time by $\sigma_k$.

## 8. Forecasts by communication (item 199)

A coordinate $i=(j,0)$ read before the act. The communications of the menu's slots form a finite alphabet, the class $\mathsf c(x)$
of each slot fixed in advance, $\mathsf c_0$ the reference plan's. $\mathcal A^{\mathsf c}$, $\mathcal R^{\mathsf c}$: the starts
whose draw has communication $\mathsf c$; $\mathcal A^{0}$, $\mathcal R^{0}$: those with $\mathsf c_0$.

**A communication other than the reference plan's: yes, with the families added and a baseline per class** *(proved here from the
lemma)*. For $x$ with $\mathsf c(x)=\mathsf c\ne\mathsf c_0$ the forecast in the charge is $\hat\ell_{k,i}(x)=\mathbb
E_{d_k}[L^j_k\mid\text{A-start}\wedge \mathrm{Com}^{\mathsf c}_k]$, its baseline is $\hat\ell_{k,i}(0;\mathsf c)=\mathbb
E_{d_k}[L^j_k\mid\text{R-start}\wedge\text{the replaced draw has communication }\mathsf c]$, and the charge's term is their positive
difference. The two test families with those conditions have the realised occasions $\mathcal A^{\mathsf c}$ and $\mathcal
R^{\mathsf c}$. If none of their test traders exploits his market and the record settles $\mathrm{Com}$ and the class of a replaced
draw, the lemma gives each forecast vanishing signed mean error over its own sample: (L2) on $\mathcal A^{\mathsf c}$, (L3) on
$\mathcal R^{\mathsf c}$; the coin is fair given the draw, so balance of the baseline is Theorem B's. With the pair $(\mathcal
A^{\mathsf c},\mathcal R^{\mathsf c})$, `Explore.conclusion4_on` (any pair of indicators, any set of coordinates) gives T1 (c) for
these coordinates, class by class. A baseline pooled over the classes would set a plan of class $\mathsf c$ against reference
occasions at which another class was drawn.

**The reference communication: no; an invariance stands in its place.** For $x=(\mathsf c_0,u)$, $u$ not the reference act, the
forecast in the charge is the R-conditioned forecast of slot $0$. Its testing event is an R-start, and $x$ runs at A-starts and at
unselected draws: **it is tested on no occasion at which $x$ runs, and no family can make it so.** What holds is about the loss
itself, under a hypothesis stronger than (PE).

**(AI), assignment invariance**, for type $j$: at a selected episode $k$ whose draw has communication $\mathsf c_0$, the eventual
scored loss $L^j_k$ is a function of what was generated before the coin of $k$ and of the outside inputs other than that coin:
changing the assignment from his plan to the reference plan leaves it unchanged, the effects through his later decisions included.

**Proposition F** *(proved here from (AI), (H2⁺) and a settlement lag)*. Assume (AI) for type $j$, (H2⁺), and that $L^j_k$ is
settled within $\ell$ episodes. Then, almost surely on the event that the selected episodes with $\mathsf c(a_k)=\mathsf c_0$ are
infinitely many, $\langle L^j\rangle^{\mathcal A^{0}}_n-\langle L^j\rangle^{\mathcal R^{0}}_n\to0$. *Proof.* Let $\epsilon_k=\pm1$
be the coin, $Y_k=L^j_k$ at such an episode and $0$ elsewhere, $\mathcal F_k$ everything generated before the coin of $k$, $\mathcal
Z_k$ the outside inputs other than that coin. By (AI) $Y_k$ is measurable with respect to $\mathcal F_k\vee\mathcal Z_k$, and by
(H2⁺) $\mathbb E[\epsilon_k\mid\mathcal F_k\vee\mathcal Z_k]=0$; so $\mathbb E[\epsilon_kY_k\mid\mathcal F_k]=0$. This centred
conditional moment is the only use of $\mathcal Z_k$: no filtration is enlarged. $Y_k$ is not known at the next coin, so split the
episodes into the $\ell+1$ residue classes modulo $\ell+1$. Along one class $\epsilon_kY_k$ is $\mathcal F_{k+\ell+1}$-measurable
with conditional mean $0$ given $\mathcal F_k$: a martingale difference sequence bounded by $1$. With $N^r_k$ the number of such
episodes of the class up to $k$, known before the coin of $k$, $\sum_k\epsilon_kY_k/(1+N^r_k)$ converges almost surely (its
conditional variances sum to at most $\sum_m(1+m)^{-2}$), and Kronecker's lemma gives $\sum_{k<n}\epsilon_kY_k=o(1+N^r_n)$ in the
class. Summing the classes, $\sum_{k<n}\epsilon_kY_k=o(N_n)$, $N_n$ the number of such episodes; the same with $Y_k=1$ gives
$|\mathcal A^0_n|-|\mathcal R^0_n|=o(N_n)$; and the difference of the two means is $2N_n^{-1}\sum_{k<n}\epsilon_kY_k+o(1)$.
$\square$

**What gives (AI), and what does not.** The judgment is read before the act and after the same communication, so it is the same
under both assignments once the record's row *no effect of the label* holds up to the reading; the question is the scored fact. (AI)
holds where the fact is fixed before the coin, or is resolved by something no act and no later decision of his can move. It does not
follow from (PE), which fixes the outside randomness, the coin included, and replaces the act: the coin enters the record, his later
prices and the conduct of later slots read the record, and the fact may depend on them. *Instance.* Her judgment is $\tfrac9{10}$ on
a fact $Y$, under the squared loss; $x$ has the reference communication; at the first draw episode after the stretch the conduct of
the plan that runs sets $Y=0$ if the record shows an A-start and $Y=1$ if it shows an R-start. Replacing the act with the coin fixed
changes nothing, so (PE) holds; the losses are $\tfrac{81}{100}$ on $\mathcal A^0$ and $\tfrac1{100}$ on $\mathcal R^0$, a
difference of $\tfrac45$ at every $n$. In the composed rule his prices read the assignment (the loss families are conditioned on it)
and what ran is recorded, so for a fact his later conduct can move nothing gives (AI), and Proposition F says nothing of a plan with
the reference communication.

Over all starts the difference of the two samples' mean losses is the mixture, by the shares of $\mathcal A_n$ in the classes, of
the per-class differences, up to $o(1)$: under (AI) the class $\mathsf c_0$ contributes $0$ in the limit, and each other class at
most its average charge on $\mathcal A^{\mathsf c}$. **Open in item 199:** (AI) and (PE) are hypotheses on the record; item 199
(b)'s instance is not built; nothing is in Lean.

## 9. What the composition does not give, and an order of formalisation

- **A theorem.** C2, C3 and C5 are proved at sequence level on this page; (u1) to (u5), the densities and Propositions E, T, L and F
  rest on paper arguments with (D′), (G), (LB), (H2⁺); V-c is a target.
- **Membership** in the existence theorem's class of any trader weighted by $\vartheta_k$, $\rho_k$ or $\kappa_k/c_0$, or of any
  family conditioned on a communication.
- **Legitimacy.** Restraint is not given that name; trust preservation is a target (`TRUST.md`); nothing is said of an unprotected
  judgment her approvals rest on, or of her evaluations and values.
- **Plans outside $E$, at the edge of the tolerance,** or kept inadmissible by his forecasts (the result's §4.4, *the limit*); free
  use of a plan whose charge does not fall; anything early in instance (ii); a rate; an event bound below one; a selection
  probability that does not vanish; the principal as a market (`WEAKER.md` for one weaker by class). The result's §7 stands as
  written.

| step | first Lean target | what would count as its failing |
|---|---|---|
| 1. the execution law | the composed rule as a kernel on records: the per-plan selection law, the label probabilities of §1, the budget invariant | the label probability of slot $0$ at the episode with $\gamma_k<1$ is not a function of what precedes the draw |
| 2. margin and odds | Proposition M for a structure carrying $\omega$, $\bar g$, $\hat g$, $\pi$, $\gamma$, with an inhabitant; formula (O) as a feature | (O)'s floor $\phi_k$ is not a rational function of the day's prices of bounded rank, so that Lemma W cannot take the odds as a weight |
| 3. A, K, S, C3, C5 | Proposition A from `menu_unbiased` on a sub-menu; Lemma K from `weighted_unbiased`; Proposition S; C3; C5's chain over a weighted sample | the sub-menu's sampled occasions do not meet `menu_unbiased`'s hypotheses when the slots outside $A^0$ are drawn finitely often |
| 4. (u1) to (u4) | the transfers from the odds-weighted samples to the labelled ones under (D′), (G), (LB), with the selection correction | an exact model in which (u1) to (u5) hold and C5's conclusion fails; or (u3) needs a weight that is not a feature of the forecast day |
| 5. the gate and the likelihood lemma | Lemma E and Proposition E for a `Protocol` with a booked expected charge; Proposition T; the step of Proposition L from excluded candidates to charge $0$ | `maxCharge` over the remaining candidates is positive for a plan with non-positive rise under the truth |
| 6. communication invariance | T1 (c) on $(\mathcal A^{\mathsf c},\mathcal R^{\mathsf c})$ with families and baselines by class; Proposition F's sequence-level core | the delayed martingale needs a settlement lag the record does not bound |
| 7. a vanishing cost | the summation by parts of §7 (3) as a lemma on sequences | the two-sided bound at the scale of the weighted mass does not pass to the labelled sample at scale $o(P_n)$ |
