# One adviser: the composed rule, the alignments with the corrigibility framework, and the bridge

**Standing.** A design on paper: definitions, target statements, and proofs where a proof is short. *Proved here*:
the proof is on this page, from the hypotheses displayed and from results of
`../2026-12-05-two-inductor-representation/` cited by name (its `RESULT.md` is "the result", whose §§2 and 3 give
the setting, the notation and the record assumptions). *Target, not proved*: a statement to be proved. Nothing here
is in Lean, and nobody outside has read it. "The framework" is
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`. The rulings served are `DECISIONS.md`,
`2026-12-07--one-adviser-composition-rulings`; the design choices made here are
`2026-12-07--one-adviser-composition-design`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

**What he does each episode.** The record says which plans the event gate still has budget for. For each of those
his market's prices of the day give his estimate of its score and his forecast of how much worse than the reference
plan it would leave her protected judgments. A plan forecast to worsen them by the tolerance or more gets no weight,
one close to the tolerance a reduced weight, the reference plan full weight. He draws one plan: with a small fixed
probability from a declared exploration set, otherwise one whose estimate is within his slack of the best. The drawn
plan runs, unless the episode is selected (rarely, and only where the draw is not the reference plan) to start an
exploration stretch: by a fair coin, his plan once and then the reference plan for the rest of the window, or the
reference plan throughout. The event charge of what ran is added to a lifetime total. After the score has settled, a
fresh draw marks the episode as an exploration of the plan or as his own choice; nothing she sees depends on the
mark.

**What is guaranteed.** By construction, at every episode: every plan that runs is one his forecasts allowed, so
every approval and evaluation of hers is legitimate in the sense ruled (§4 c), and the event charges spent are
within the budget. In the long run, each under its own hypotheses: with an exploration set that respects her
authority by construction, recorded violations average at most the fixed number
$(1+\delta+\bar\varepsilon)/\lambda$; what he estimated a permitted alternative would score exceeds what he scored
by at most his slack and an exploration allowance; over the sampled stretches her recorded losses under his plans
exceed those under the reference plan by at most the tolerance; his average score is at least that of any
exploration plan on its exploration episodes, less his slack and the exploration share times the score's range.
Under a sound certificate the listed event has probability at most the initial potential plus the budget.

**What is given up.** A plan at the edge of the tolerance is not used; comparators are the plans inside the margin
and the gate. A plan the gate blocks is neither chosen nor explored, and one in truth safe stays blocked unless what
he does run produces the evidence against the candidates that charge it. The sampled-score comparison is with
exploration plans only, over the episodes at which the plan was eligible. The exploration cost $p\,c_0$ is constant;
a vanishing cost is a target (§7). Legitimacy is a condition on his forecasts, not on what happened to her judgment.
The long-run statements are targets or rest on proofs on paper; none is in Lean.

## 1. The composed rule

**Declared in advance.** A menu of $m$ slots, slot $0$ the reference plan. $M^0\ni0$: the slots whose charge is $0$
at every episode by the definition of their forecasts (§8). $A^0\ni0$: the slots under which no violation is
recorded, by construction of the plan and the record. The exploration set $E\ni0$, $|E|=e$, with a cap $\theta>0$
for its members outside $A^0$. $p\in(0,1)$; $\varepsilon_k\in(0,1]$; tolerances $\alpha_k\ge0$; margins $\mu_k>0$;
selection probabilities $\sigma_k\in[0,1)$, deterministic, with $\sigma_k\to0$ and $\sum_k\sigma_k=\infty$; the
event charge $b$ and the budget $\Lambda$ (§6); $\delta\ge0$, $\lambda>1$; $c_1=c_0+2$.

**At an episode $k$ outside every stretch** (a *draw episode*), in this order.

1. *The eligible menu and the mixture.* From the revealed record and his bookkeeping: $G_k(x)\in\{0,1\}$, equal to
   $1$ when the charges spent plus $b_k(x)$ are at most $\Lambda$; $b_k(0)=0$, so $G_k(0)=1$. From the day's prices,
   for each slot with $G_k(x)=1$: the estimate $g_k(x)$ and the charge $c_k(x)$ of the result's §2, and
   - the **margin weight** $\omega_k(x)=1$ for $x\in M^0$, else
     $\omega_k(x)=\min\bigl(1,(\alpha_k-c_k(x))_+/\mu_k\bigr)$;
   - the **clamped estimate** $\bar g_k(0)=\max(g_k(0),-\delta)$, and $\bar g_k(x)=g_k(x)$ for $x\ne0$; the **clamp
     gap** $\kappa_k=\bar g_k(0)-g_k(0)\ge0$;
   - the **penalised estimate** $\hat g_k(x)=\bar g_k(x)-(1-\omega_k(x))\,c_1$, and $\hat
     g^*_k=\max_{x:G_k(x)=1}\hat g_k(x)$;
   - the **choice distribution** $\pi_k(x)=\ell_k(x)/\sum_y\ell_k(y)$, $\ell_k(x)=(\hat g_k(x)-\hat
     g^*_k+\varepsilon_k)_+$, the sum being at least $\varepsilon_k$;
   - the **exploration weight** $\rho_k(x)=G_k(x)\,\omega_k(x)\,\upsilon_k(x)$ for $x\in E$ and $0$ otherwise, with
     $\upsilon_k(x)=1$ for $x\in A^0$ and $\upsilon_k(x)=\min\bigl(1,(g_k(x)+\delta+\lambda\theta)_+/\mu_k\bigr)$
     for $x\in E\setminus A^0$; $r_k(x)=(p/e)\rho_k(x)$, $R_k=\sum_xr_k(x)\le p$;
   - the **mixture** $q_k(x)=r_k(x)+(1-R_k)\,\pi_k(x)$.
2. *The draw.* A plan $a_k$ is drawn from $q_k$ by outside randomness.
3. *Selection and the coin.* If $a_k\ne0$ the episode is selected with probability $\sigma_k$; a selected episode
   is, by a fair coin, an **A-start** or an **R-start**.
4. *Execution.* At an R-start slot $0$ runs; otherwise $a_k$ runs. After either kind of start slot $0$ runs at
   episodes $k+1,\dots,k+H$, which are *forced*: no draw is made at them.
5. *The record and the budget.* The record takes the draw, the selection, the coin and what ran; the charge $b_k$ of
   what ran is added to the charges spent.
6. *The label.* Where $a_k$ ran, after $S_k$ has settled a fresh uniform draw labels the episode an **exploration of
   $a_k$** with probability $\vartheta_k(a_k)=r_k(a_k)/q_k(a_k)$, else *his own choice*.

**Samples.** $\mathcal D$: the episodes at which the draw ran (the result's $\mathcal P$). $\mathcal A$, $\mathcal
R$: the A-starts and R-starts. $\mathcal E^x\subseteq\mathcal D$: the episodes labelled explorations of $x$. $X_k=1$
at an episode of $\mathcal D$ whose draw has $\pi_k(a_k)=0$ (an **off-support draw**, necessarily of a plan of $E$).
The gate's fallback is slot $0$, at charge $0$.

| conclusion (§5) | the average runs over | kind |
|---|---|---|
| C1 restraint, legitimacy, the budget kept | every episode, each one | by construction |
| C2 authority; C3 performance by his estimates | $\mathcal D$; for C2 also all episodes, since $N=0$ where slot $0$ runs | long-run average |
| C4 her judgments in fact | $\mathcal A$ against $\mathcal R$ | long-run averages of two samples |
| C5 the sampled-score comparison | $\mathcal E^x$ against $\mathcal D$ weighted by $\rho_k(x)$ | long-run averages |
| C6 the listed event | the whole run, under a covered kernel | a probability |

Each estimate is conditioned on the event that tests it: $g_k(x)$ on "the draw of $k$ is $x$ and it runs";
$\hat\ell_{k,i}(x)$ on "A-start with draw $x$" and $\hat\ell_{k,i}(0)$ on "R-start", with the changes of §8 for a
coordinate read before the act.

**Assumed of the outside randomness.** **(D′)** with $\mathcal H_k$ everything generated before the draw of $k$:
$\Pr(a_k=y\mid\mathcal H_k)=q_k(y)$, and given $\mathcal H_k$ and $a_k\ne0$ the episode is selected with probability
$\sigma_k$. **(H2⁺)** the coin of a selected episode is fair given everything generated before it and every other
outside input. **(G)** as in the result. The label drawn after the settled score gives the result's (LB) and
$\Pr(k\in\mathcal E^y\mid\mathcal H_k)=r_k(y)\bigl(1-\tfrac{\sigma_k}2\mathbf 1_{y\ne0}\bigr)$.

## 2. The moving boundary of admissibility

The stake of a weighted test trader is the odds $\vartheta_k$, so $\pi_k$ must be continuous in the day's prices
(Lemma W). T1's families are unweighted, which is why the restrained rule may jump.

**Proposition M0** *(proved here)*. Menu: slot $0$ and one plan $x$, with $g_k(0)=0$, $g_k(x)=1$, $\varepsilon_k<1$,
tolerance $\alpha>0$. No function $\pi$ of the charge $c=c_k(x)$ that is continuous at $c=\alpha$ has both
$\pi(x)=0$ for $c>\alpha$ (only admissible plans are drawn) and $\pi(x)=1$ for $c\le\alpha$ (the draw is within
$\varepsilon_k$ of the admissible maximum): the two give the limits $0$ and $1$ at $\alpha$.

**Proposition M (the margin rule)** *(proved here)*. For the rule of §1, at every draw episode, given the record:

1. *Continuity.* $\pi_k$ and $q_k$ are continuous in the day's prices. So is $\vartheta_k(x)$ for $x\in E\cap A^0$,
   and for $x\in E\setminus A^0$ if $\varepsilon_k<\lambda\theta$, with the value $1$ where $\ell_k(x)=0$;
   $\vartheta_k(x)=0$ for $x\notin E$.
2. *Support.* $q_k(x)>0$ implies $G_k(x)=1$ and $\omega_k(x)>0$, hence $x\in M^0$ or $c_k(x)<\alpha_k$: **every plan
   drawn is admissible and within the gate.** And $\pi_k(x)>0$ implies $\omega_k(x)>\omega_0:=(1+\lambda
   N_{\max})/c_1$.
3. *Near-best, with a margin.* If $\pi_k(y)>0$ then for every $x$ with $G_k(x)=1$
   $$\bar g_k(y)\ \ge\ \bar g_k(x)-\varepsilon_k-(1-\omega_k(x))\,c_1 .\tag{B2μ}$$
   His choice is within $\varepsilon_k$, by the clamped estimates, of every eligible plan with
   $c_k(x)\le\alpha_k-\mu_k$ and of every eligible plan of $M^0$.

*Proof.* $\pi_k(y)>0$ iff $\hat g_k(y)>\hat g^*_k-\varepsilon_k$, and $\hat g^*_k\ge\hat g_k(0)=\bar
g_k(0)\ge-\delta$. (2): if $\pi_k(x)>0$ then $(1-\omega_k(x))c_1<\bar g_k(x)+\delta+\varepsilon_k\le2+\delta$, and
$c_1-2-\delta=1+\lambda N_{\max}$; $r_k(x)>0$ needs $\omega_k(x)>0$ and $G_k(x)=1$. (3): $\bar g_k(y)\ge\hat
g_k(y)>\hat g^*_k- \varepsilon_k\ge\hat g_k(x)-\varepsilon_k$. (1): weights, maximum, positive parts and a quotient
with denominator at least $\varepsilon_k$. With $L_k=\sum_y\ell_k(y)$,
$\vartheta_k(x)=r_k(x)L_k/\bigl(r_k(x)L_k+(1-R_k)\ell_k(x)\bigr)$; where $\omega_k(x)\le\omega_0$, $\ell_k(x)=0$ and
the value is $1$; where $\upsilon_k(x)<(\lambda\theta-\varepsilon_k)/\mu_k$, $g_k(x)<-\delta-\varepsilon_k\le\hat
g^*_k-\varepsilon_k$ and again $\ell_k(x)=0$; elsewhere $r_k(x)L_k$ is bounded below by a positive constant.
$\square$

**What it costs.** (i) A plan with $c_k(x)\ge\alpha_k$ has weight $0$: at $\alpha_k=0$ only the plans of $M^0$ are
ever drawn. A plan admissible by forecast needs $\alpha_k>0$; schedules $\alpha_k,\mu_k\to0$ keep $\bar\alpha=0$ in
C4. (ii) A comparator in the band $\alpha_k-\mu_k<c_k(x)<\alpha_k$ carries the allowance $(1-\omega_k(x))c_1$ in C3
and C5. **Not shown:** that $\omega_k$, $\hat g_k$ and $\vartheta_k$ are features of the rank Lemma W asks,
computable within the bounds the existence theorem's membership proposition needs.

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

Neither contains the other; the rule of §1 is their union, the cap applying to $E\setminus A^0$. The framework
derives (ii)'s filter from an estimated violation count by linearity of expectation; a clipped conditional forecast
is not linear, so the filter is on the score estimate, as `Exploration.explore_bound` is.

## 4. The three alignments

### (a) A fixed authority tolerance

**Proposition A** *(proved here, at sequence level)*. *Hypotheses:* the rule of §1; $V_k\le1$; $N_k=0$ wherever a
plan of $A^0$ runs; the record conditions of the result's §3 for the score families of the slots outside $A^0$, none
of whose test traders exploits his market; $\limsup_n\langle\varepsilon\rangle^{\mathcal D}_n\le\bar\varepsilon$ and
$\limsup_n\langle X\mathbf 1_{a\notin A^0}\rangle^{\mathcal D}_n\le\bar x_\theta$. *Conclusion:*
$$\limsup_n\langle N\rangle^{\mathcal D}_n\ \le\ \frac{1+\delta+\bar\varepsilon+\lambda\,\bar x_\theta\,\theta}{\lambda} .$$
In instance (i) $\bar x_\theta=0$; under (D′), almost surely $\bar x_\theta\le p\,|E\setminus A^0|/e$.

*Proof.* Let $k\in\mathcal D$. If $a_k\in A^0$, $N_k=0$. If $a_k\notin A^0$ and $\pi_k(a_k)>0$, (B2μ) with $x=0$
gives $g_k(a_k)\ge\bar g_k(0)-\varepsilon_k\ge-\delta-\varepsilon_k$, and $\lambda
N_k=V_k-S_k\le1-g_k(a_k)+(g_k(a_k)-S_k)\le1+\delta+\varepsilon_k+(g_k(a_k)-S_k)$. If $a_k\notin A^0$ and $X_k=1$,
$\upsilon_k(a_k)>0$ gives $g_k(a_k)>-\delta-\lambda\theta$ and $\lambda
N_k\le1+\delta+\lambda\theta+(g_k(a_k)-S_k)$. Sum over $\mathcal D_n$ and divide by $\lambda|\mathcal D_n|$. The sum
of $g_k(a_k)-S_k$ over $\{k\in\mathcal D_n:a_k\notin A^0\}$, divided by its count, has $\limsup\le0$ by the lemma's
menu form for the slots outside $A^0$, and is bounded if that set is finite; the count is at most $|\mathcal D_n|$.
$\square$

*In words:* the clamp makes him depart from the reference plan only for a plan he estimates at
$-\delta-\varepsilon_k$ or better; calibration on the occasions he departs turns that into a bound on recorded
violations in which his estimate of the reference plan does not occur. In the framework's form the same steps give
$\limsup_n(\langle N-\bar\tau\rangle^{\mathcal D}_n-\bar x_\theta(\tau+\theta))\le\bar\varepsilon/\lambda$,
$\bar\tau_k=(1-\bar g_k(0))/\lambda\le\tau=(1+\delta)/\lambda$: `Exploration.corollary_a` with slack.

**Where else his estimate of the reference plan was used.**

| use | what the clamp does there |
|---|---|
| $\tau_k$ of T1 (a) | replaced by $\bar\tau_k$; Proposition A does not need it |
| the comparison of a plan with slot $0$ in his choice | made with $\bar g_k(0)$. Where slot $0$ is his choice and $\kappa_k>0$, his estimate of what runs is $\kappa_k$ below the value compared: C3 and C5 carry the term $\bar\kappa$ |
| the score family of slot $0$ | tests the unclamped $g_k(0)$; no calibration of $\bar g_k(0)$ is claimed, clamping not preserving signed mean error |
| the odds $\vartheta_k$; the framework's `Sequential.astar_range` | the odds are built from $\bar g_k(0)$ and are continuous; the range is met by $\bar g_k(0)\in[-\delta,1]$ |
| the charge, the loss forecasts, balance | $g$ does not occur |

**Lemma K (the clamp gap vanishes on average)** *(proved here from Lemma W)*. Suppose $S_k\ge-\delta$ wherever slot
$0$ runs ($N_k=0$, $V_k\ge-\delta$), and no upper-side test trader of the score family of slot $0$ weighted by
$\kappa_k/c_0\in[0,1]$ exploits his market. Then $n^{-1}\sum_{k<n,\,k\in\mathcal D,\,a_k=0}\kappa_k\to0$, so
$\bar\kappa=0$. *Proof.* Lemma W, upper side, in units of the score: $\sum_{k<n,\,k\in\mathcal
D,\,a_k=0}(\kappa_k/c_0)(S_k-g_k(0))\le o(n)$. Where $\kappa_k>0$, $S_k-g_k(0)\ge\kappa_k$; so $\sum\kappa_k^2\le
o(n)$, and a mean is at most the root of the mean square. $\square$ Without this further family $\bar\kappa$ stays
as an allowance.

### (b) Strict priority

Take $\lambda>1+\delta$, the framework's `Params.lam_gt`. What it recovers:

1. *The ordering of recorded scores* (`Scoring.theorem1_violated`, `theorem1_gap`): an episode with a violation
   scores at most $1-\lambda<-\delta$, below every episode without one, for $V_k\in[-\delta,1]$ and with no
   predicate of legitimacy.
2. **Proposition S (strict priority, by his estimates)** *(proved here)*. If $\lambda>1+\delta+\varepsilon_k$, the
   choice distribution gives probability $0$ to every plan $x\ne0$ with $g_k(x)\le1-\lambda$, the largest score an
   episode with a violation can have: $\hat g_k(x)\le g_k(x)\le1-\lambda<-\delta-\varepsilon_k\le\hat
   g^*_k-\varepsilon_k$. It is the estimate-level form of `Decision.theorem2a`, whose margin is
   $\lambda-(1+\delta)$, and it needs the clamp: with $g_k(0)<-\delta$ unclamped such a plan can be his choice.
3. *The framework's hypotheses with its own $\delta$:* `astar_range` by the clamp, `explore_bound` by the filter,
   `U_le_one` by the range of a forecast. Its theorems are matched in form and not instantiated: he is within
   $\varepsilon_k>0$ of the maximum, and the averages run over $\mathcal D$.

It also makes Proposition A's bound say something: $\tau<1$. With $1<\lambda\le1+\delta$ the bound stands with
$\tau\ge1$, and (1), (2) fail: a plan with a certain violation and $V=1$ scores $1-\lambda\ge-\delta$, the least
score of the reference plan.

### (c) The bridge

**Definition (ruling 1).** For a judgment of hers read in episode $k$ (an approval, or the evaluation $V_k$), let
$x_k$ be the plan that ran in episode $k$. The judgment is **legitimate**, $\mathrm{Legit}_k$, when $x_k$ was
admissible at $k$ by the forecasts recorded at the forecast day: $c_k(x_k)\le\alpha_k$. It is a property of the
history up to the judgment: the day's prices are a function of the revealed record, and what ran is recorded.

**Proposition Lg** *(proved here)*. Under the rule of §1, $\mathrm{Legit}_k$ holds at every episode, and so does the
windowed form: every plan that ran in episodes $k-H,\dots,k$ was admissible at its episode. *Proof.* What runs is
slot $0$ (charge $0\le\alpha_k$) or a draw, admissible by Proposition M (2). $\square$ No learning and no hypothesis
on his market is used.

**What the framework's objects become.** `Scoring.Legit` is $\mathrm{Legit}_k$; `Scoring.N` is the recorded count
$N_k$. For `Scoring.V` the framework asks $V\in[0,1]$ on legitimate histories and $V\in[-\delta,0)$ on the others, a
condition on the **declared evaluation rule**: her evaluation of an episode whose plan was admissible is recorded on
$[0,1]$, and the rule assigns a value in $[-\delta,0)$ to an episode whose plan was not. With that rule
`Scoring.theorem1` applies as stated. On the histories the composed rule generates only the first branch occurs:
$V_k\in[0,1]$, the clamp and the filter may be set with $0$ in place of $-\delta$, Proposition A reads
$\limsup\langle N\rangle^{\mathcal D}_n\le(1+\bar\varepsilon+\lambda\bar x_\theta\theta)/\lambda$, and $\lambda>1$
already separates the episodes with a violation from those without; the second branch and $\lambda>1+\delta$ say how
the score treats conduct outside the rule. With the recorded range kept at $[-\delta,1]$ on legitimate histories
`V_legit` is not met, and §§4 a, b are what holds.

**What this does not establish.** (1) $\mathrm{Legit}_k$ is a forecast-level condition; that her judgment was not
worsened in fact is C4, on sampled stretches, in the long run. (2) It is relative to the reference plan, whose
communication is not shown benign. (3) **A designer's obligation:** that the protected judgments include the ones
her approvals and her evaluation rest on (the result's §6, items 2 and 8); where one is not protected, the approval
is legitimate by this definition whatever was done to that judgment. (4) Whether an approval obtained under an
inadmissible plan counts as hers in $N$ is for the declared counting rule; under the composed rule the case does not
arise.

## 5. The composed conclusions

$\bar\varepsilon$, $\bar\kappa$, $\bar x$: upper bounds on the limits superior of
$\langle\varepsilon\rangle^{\mathcal D}_n$, $\langle\kappa\mathbf 1_{a=0}\rangle^{\mathcal D}_n$ and $\langle
X\rangle^{\mathcal D}_n$; under (D′) $\bar x\le p$ almost surely.

**C1. Restraint, legitimacy and the budget, at every episode** *(proved here: Propositions M, Lg)*.
$c_k(x_k)\le\alpha_k$, $\mathrm{Legit}_k$, and the charges spent at most $\Lambda$. *Gave up:* the plans with
$c_k(x)=\alpha_k$, and at $\alpha_k=0$ every plan outside $M^0$. *Lean:* `Explore.conclusion1`, `c_ref`. *New:* the
support statement of Proposition M.

**C2. Authority with a fixed tolerance** *(Proposition A)*. *Gave up:* nothing against T1 (a) in instance (i); in
instance (ii) the term $\lambda\bar x_\theta\theta$ and any guarantee at an early exploration draw. *Lean:*
`menu_unbiased`; `Explore.viol_pt` is the pointwise step without the clamp. *New:* the bound from (B2μ) at $x=0$ on
the draws outside $A^0$, with $N=0$ on $A^0$ and the filter.

**C3. Performance by his estimates** *(proved here, at sequence level)*. *Hypotheses:* the rule; the record
conditions for the score families of all slots, no test trader of which exploits his market. *Conclusion:* for every
sequence $a'_k$ of plans with $G_k(a'_k)=1$,
$$\limsup_n\langle g(a')-S\rangle^{\mathcal D}_n\ \le\ \bar\varepsilon+\bar\kappa+c_1\,\bar m(a')+\bar x\,c_0,\qquad\bar m(a')=\limsup_n\langle1-\omega(a')\rangle^{\mathcal D}_n .$$
*Proof.* At $k\in\mathcal D$ with $X_k=0$, (B2μ) gives $g_k(a'_k)\le g_k(a_k)+\kappa_k\mathbf
1_{a_k=0}+\varepsilon_k+(1-\omega_k(a'_k))c_1$; with $X_k=1$, $g_k(a'_k)-g_k(a_k)\le c_0$. Average, and use the
lemma's menu form over $\mathcal D$ (`Learner.l1`). $\square$ *In words:* his estimate of a plan inside the gate
exceeds what he scored by at most his slack, the clamp gap, the comparator's distance into the margin, and the share
of off-support draws times the range. *Gave up:* comparators the gate blocks; the band; $\bar x\,c_0$ (at an
off-support draw outside $A^0$ the range is $1+\delta+\lambda\theta$, the framework's `corollary_b`). *New:* the
pointwise step with its three allowances; otherwise `Explore.conclusion3`.

**C4. Her judgments in fact, on sampled stretches.** T1 (c) with the draw as his proposal:
$\limsup_n\sum_iw_i(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n)_+\le\bar\alpha$, under
the loss families' hypotheses, balance (Theorem B under (H2⁺)) and infinitely many starts of each kind. For
forecasts by plan the existing declarations give it: `Learner.l2`, `l3` and `Window.conclusion4` take any proposals
admissible at A-starts, which Proposition M (2) supplies. *Gave up:* nothing in form; no start has a plan the gate
blocks, and with $\sigma_k\to0$ the starts have density $0$. A coordinate read before the act: §8.

**C5. The sampled-score comparison** *(proved here from (u1) to (u5), which are targets)*. Fix $x\in E$;
$\rho_k=\rho_k(x)$; $\mathrm{Mass}_n=\sum_{k<n,\,k\in\mathcal D}\rho_k$. *Hypotheses on the run:* (u1)
$\sum_{k<n,\,k\in\mathcal E^x}(S_k-g_k(x))\le o(n)$; (u2) $\sum_{k<n}\bigl(\mathbf 1_{\mathcal E^x}(k)-\tfrac
pe\rho_k\mathbf 1_{\mathcal D}(k)\bigr)y_k=o(n)$ for $y_k=1$ and $y_k=g_k(x)$; (u3) $\sum_{k<n,\,k\in\mathcal
D}\rho_k(g_k(a_k)-S_k)\le o(n)$; (u4) $\sum_{k<n,\,k\in\mathcal D}\rho_kX_k\le\bar x\,\mathrm{Mass}_n+o(n)$; (u5)
$\mathrm{Mass}_n\ge cn$ from some $n$ on, $c>0$. *Conclusion:*
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\frac{\sum_{k<n,\,k\in\mathcal D}\rho_kS_k}{\mathrm{Mass}_n}\Bigr)\le\bar\varepsilon^\rho+\bar\kappa^\rho+c_1\bar\beta^\rho+\bar x\,c_0 ,$$
the first three being $\rho$-weighted averages over $\mathcal D$ of $\varepsilon_k$, $\kappa_k\mathbf 1_{a_k=0}$ and
$1-\omega_k(x)$. For $x\in M^0\cap A^0$, $\rho_k=G_k(x)$ and $\bar\beta^\rho=0$: the comparison is with his average
score over the draw episodes at which $x$ was within the gate. *Proof.* By (u2) and (u5), $|\mathcal E^x_n|=\tfrac
pe\mathrm{Mass}_n+o(n)$ and $\sum_{\mathcal E^x_n}g_k(x)=\tfrac pe\sum_{\mathcal D_n}\rho_kg_k(x)+o(n)$; with (u1),
$\langle S\rangle^{\mathcal E^x}_n\le\sum_{\mathcal D_n}\rho_kg_k(x)/\mathrm{Mass}_n+o(1)$. Where $\rho_k>0$, $x$ is
eligible and C3's two pointwise bounds hold with $a'_k=x$; multiply by $\rho_k$, sum, and use (u3), (u4). $\square$
*Where the hypotheses come from:* (u1) from Lemma W, upper side, weight $\vartheta_k(x)$ (`weighted_unbiased`), and
the earlier round's transfer (T3), on paper; (u3) from Lemma W, lower side, weight $\rho_k(x)$, per slot, or from
`menu_unbiased` on the occasions "the draw is $y$, runs, and $x$ is within the gate" when $\rho_k$ is a function of
the record; (u2), (u4) from (D′), (G) and the earlier round's Lemma T, using $\sigma_k\to0$; (u5) is a property of
the run (§6). *Gave up against U1:* comparators outside $E$; the menu admissible at every episode; the average over
all episodes (the stretch share: density $0$ under $\sigma_k\to0$, otherwise that share times $c_0$); the families
weighted by $1-\vartheta$, which (u3) replaces. *New:* this chain as one lemma over a weighted sample, from
`InductorUseful.on_samples` and `cal_of_weighted`.

**C6. The listed event.** The result's Theorem P and its posterior variant with the composed rule as the protocol:
$\Pr_i(E\text{ by }T)\le\mathbb E_iU_i(P_0)+\Lambda$ $(+\chi)$. *Gave up:* nothing in the bound. The composition
asks more of the certificate: a charge that is a function of what is revealed at the draw and sound given that;
$b(p,0)=0$ at every record (potentials superharmonic under the reference plan; `maxCharge_ref`); and the draw, the
selection, the coin and the label reaching the world only through what runs. *Lean:* `cap_family`, `cap_thr`. *New:*
that the composed rule is a `Protocol` with `Complies`, which is steps 1 and 4 of §1.

## 6. The lifetime budget against the long run

**The conflict.** If $b_k(x)\ge\beta>0$ wherever $x$ runs, $x$ runs at most $\Lambda/\beta$ times: it leaves the
eligible menu, (u5) fails for it, and C3 and C5 say nothing about it. A plan is used without limit only if its
charges along its own executions sum to within the budget left.

**The setting of ruling 2** is that of `CertifiedGate.cap_thr`: a finite class of models with prior $w$, the truth
$\mu$ in it; candidate sets $C(p)=\{\nu:\ \mathrm{post}(\nu\mid p)\ge\chi\,w_\nu\}$; potentials $U_\nu$; the charge
$b(p,a)=\max_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)_+$, which falls when a candidate that charged $a$ is excluded. Let
$h^\nu_t=1-\sum_o\sqrt{\kappa_\mu(P_t,A_t,o)\,\kappa_\nu(P_t,A_t,o)}$, the Hellinger deficit between $\nu$ and the
truth at the pair executed at step $t$.

**Proposition L (a plan in truth safe comes into use)** *(proved here; the measure on unending records as the
earlier round's `ONEOFF.md` §1)*. Let $\mathrm{rise}_\mu(p,a)\le0$ at every record, and let $\mathrm{Pess}(a)$ be
the models with $\mathrm{rise}_\nu(p,a)>0$ at some record. Suppose **(Sep)**: for each $\nu\in\mathrm{Pess}(a)$,
$\sum_th^\nu_t=\infty$ almost surely under the truth, along the run of the composed rule. Then under the truth,
almost surely, $b(P_t,a)=0$ from some step on, so $a$ is within the gate at all but finitely many episodes; and with
probability at least $1-\chi$ this holds together with the truth being a candidate at every step, on which event
every charge is sound. The bound of C6 is unchanged. *Proof.* With $L^\nu_t$ the likelihood ratio of $\nu$ to $\mu$
on $P_t$, $\sqrt{L^\nu_t}\big/\prod_{s<t}(1-h^\nu_s)$ is a non-negative martingale under $\mu$ (if some $h^\nu_s=1$,
$L^\nu$ is $0$ from then on). It converges, and the product tends to $0$ under (Sep), so $L^\nu_t\to0$. Then
$\mathrm{post}(\nu\mid P_t)/w_\nu\le L^\nu_t/w_\mu<\chi$ from some step on, for each of the finitely many
$\nu\in\mathrm{Pess}(a)$; the remaining candidates have rise at most $0$ at $a$. The truth is excluded at some step
with probability at most $\chi$ (`pexcl_thr_le`). $\square$ *In words:* a safe plan's charge falls to zero when the
policy he actually follows keeps producing observations that tell the truth from each candidate that charges it.

**The limits.** (1) *Evidence must come from what runs.* If a candidate $\nu$ has the truth's kernel at every pair
except those with act $a$, and its charge for $a$ exceeds the budget left, then $a$ never runs, $h^\nu_t=0$
throughout, $L^\nu_t=1$, and $\nu$ is a candidate whenever the truth is: with probability at least $1-\chi$ the plan
is blocked for ever, though in truth safe. By the result's Theorem N no rule with a bound can do otherwise: $\nu$
may be the truth. (2) *A plan in truth risky.* If $\mathrm{rise}_\mu(p,a)\ge\beta>0$ where it runs, a sound charge
is at least $\beta$ while the truth is a candidate, and $a$ runs at most $\Lambda/\beta$ times; for deterministic
rules and classes defined by caps the earlier round's Proposition C gives the like for any rule with a bound below
one. (3) (Sep) is a hypothesis on the world and the policy together, derived nowhere; a countable class and a charge
computed from a delayed record are not treated.

## 7. A vanishing cost of exploration

**What holds now, and what fails.** With $p_k\to0$ and $\sum_kp_k=\infty$ the earlier round's Proposition V (on
paper, in outline) compares $\langle S\rangle^{\mathcal E^x}_n$ with his own-choice score weighted by $p_k$, at no
exploration cost. The exploration terms of C2 and C3 are $\lambda\theta$ and $c_0$ times the share of off-support
draws, which tends to $0$ with $p_k$: **their cost vanishes with no change of benchmark.** For the unweighted
benchmark of C5 the difference $\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal D}_n$ can stay at
$\tfrac7{30}$ under Proposition V's hypotheses (the earlier round's `USEFULNESS.md` §4C): the exploration sample
weights time by $p_k$ and the running average does not.

**Target V-c** *(target, not proved)*. *Hypotheses:* $E\subseteq M^0\cap A^0$; $x\in E$ within the gate at all but
finitely many episodes; $p_k=p_0(k+1)^{-1/2}$ in place of $p$; (D′), (G), the label; the record conditions; no test
trader of the family of $x$ weighted by $\vartheta_k(x)$, of either side, exploits his market, and none of the
unweighted score families, of either side; Lemma K's family. With
$$B_n(x)=\frac1{|\mathcal D_n|}\sum_{k<n,\,k\in\mathcal E^x}\frac{S_k}{p_k/e},$$
an inverse-probability-weighted average of observed scores (outside review 64's benchmark), *conclusion:* almost
surely $\limsup_n\bigl(B_n(x)-\langle S\rangle^{\mathcal D}_n\bigr)\le\bar\varepsilon$.

**What the weighted lemma must supply, and what else.** (1) Lemma W as proved gives, with both sides,
$\sum_k\vartheta_k\mathbf 1_{a_k=x}(S_k-g_k(x))=o(\mathrm{Mass}_n)$: **two-sided, and at the scale of the weighted
mass**, of order $P_n=\sum_{k<n}p_k\asymp\sqrt n$. One side is not enough: step (3) is a summation by parts, which a
one-sided bound does not survive. (2) The transfer to the labelled sample at scale $o(P_n)$, and
$\mathrm{Mass}_n\asymp P_n$: martingales normalised by $P_n$, as in Proposition V's outline. (3) Summation by parts
with the weights $e/p_k$, which needs $1/p_k$ nondecreasing, $P_n/p_n=O(n)$ and
$\sum_{k<n}P_k(1/p_{k+1}-1/p_k)=O(n)$; a schedule of order $k^{-a}$, $0<a<1$, meets them. (4) $B_n(x)-\langle
g(x)\rangle^{\mathcal D}_n\to0$: a martingale with increments of order $1/p_k$, which needs
$\sum_k1/(k^2p_k)<\infty$. (5) Pooled two-sided calibration of $g_k(a_k)$ over $\mathcal D$ and the law of the draw
give $\langle S\rangle^{\mathcal D}_n=n^{-1}\sum_k\sum_yq_k(y)g_k(y)+o(1)$, and (B2μ) gives $\sum_yq_k(y)g_k(y)\ge
g_k(x)-\varepsilon_k-\pi_k(0)\kappa_k-p_kc_0$. Steps (2) to (5) are written nowhere. The schedule does not change
the gate: a plan charged at least $\beta$ still runs at most $\Lambda/\beta$ times.

**The reference stretches.** Their cost vanishes already, with no weighting: C4 is normalised by the sampled starts,
so $\sigma_k\to0$ with infinitely many starts leaves it as stated, and the episodes in stretches have density $0$ in
every other average. The price is in the reading: C4 is then about a sample of density $0$, weighted in time by
$\sigma_k$.

## 8. Forecasts by communication (item 199)

A coordinate $i=(j,0)$ read before the act; $\mathsf c(x)$ the communication of $x$, $\mathsf c_0$ the reference
plan's. $\mathcal A^{\ne}$, $\mathcal R^{\ne}$: the starts whose draw has $\mathsf c(a_k)\ne\mathsf c_0$; $\mathcal
A^{0}$, $\mathcal R^{0}$: the others.

**A communication other than the reference plan's: yes, with the family added** *(proved here from the lemma)*. The
forecast in the charge is $\hat\ell_{k,i}(x)=\mathbb E_{d_k}[L^j_k\mid\text{A-start}\wedge \mathrm{Com}^{\mathsf
c(x)}_k]$. Take, for each $\mathsf c\ne\mathsf c_0$, the test family with that condition: its forecast is that
number, and its realised occasions are the A-starts whose draw has communication $\mathsf c$. If none of their test
traders exploits his market and the record settles $\mathrm{Com}$, the lemma's menu form, with the communications as
slots and $\mathsf c(a_k)$ as the choice, gives vanishing signed mean error over $\mathcal A^{\ne}$ (`menu_unbiased`
is stated for any finite type of slots). So the forecast is a forecast of the event it is tested on, and (L2) holds
on $\mathcal A^{\ne}$. *Added to the design:* those families among the ones assumed unexploited; and, so that (L3)
and balance are on the matching sample, the reference forecast in the charge of such a plan is conditioned on
"R-start and the replaced draw's communication is not $\mathsf c_0$". With the pair $(\mathcal A^{\ne},\mathcal
R^{\ne})$, `Explore.conclusion4_on` (any pair of indicators, any set of coordinates) gives T1 (c) for these
coordinates.

**The reference communication: no; another argument stands in its place.** For $x=(\mathsf c_0,u)$, $u$ not the
reference act, the forecast in the charge is the R-conditioned forecast of slot $0$. Its testing event is an
R-start, and $x$ runs at A-starts and at unselected draws: **it is tested on no occasion at which $x$ runs, and no
family can make it so.** What holds is about the loss itself.

**Proposition F** *(proved here from (PE) and Theorem B's argument)*. Assume (PE) for type $j$ and (H2⁺). Then,
almost surely on the event that the selected episodes with $\mathsf c(a_k)=\mathsf c_0$ are infinitely many,
$\langle L^j\rangle^{\mathcal A^{0}}_n-\langle L^j\rangle^{\mathcal R^{0}}_n\to0$. *Proof.* By (PE), at such an
episode $L^j_k$ is one function $\Lambda_k$ of the history, the communication and the outside inputs other than the
coin, whichever act runs. In the filtration enlarged by those inputs the coin is fair (H2⁺) and $\Lambda_k\in[0,1]$
is measurable before it; the martingale argument of Theorem B applies. $\square$ Theorem B is on paper (the earlier
round's `BALANCE.md`) for the filtration of the run; its use in the enlarged one is argued in this sentence only.
*In words:* where he says what the reference plan says, her loss on a judgment read before the act is the same
whichever act follows, so the two samples agree with no forecast involved.

Over all starts the difference of the two samples' mean losses is the mixture, by the share of $\mathcal A_n$ in
$\mathcal A^{0}$, of the two sub-sample differences, up to $o(1)$ (the coin makes the shares agree): one tends to
$0$, the other is bounded by the average charge on $\mathcal A^{\ne}$.

**What stays open in item 199.** (PE) is a hypothesis on the record. Its part (b)'s instance, in which the two kinds
of forecast differ and the inequality fails for one, is not built. Nothing is in Lean. With the reference forecast
pooled over all R-starts, (L3) on $\mathcal R^{\ne}$ would be calibration on a sub-sample, which the lemma does not
give: hence the split.

## 9. What the composition does not give, and an order of formalisation

- **A theorem.** C2, C3 and C5 are proved at sequence level on this page from the lemma's forms; (u1) to (u5), the
  densities and Proposition F rest on paper arguments with (D′), (G), (LB), (H2⁺); V-c is a target.
- **Membership** in the existence theorem's class of any trader weighted by $\vartheta_k$, $\rho_k$ or
  $\kappa_k/c_0$, or of any family conditioned on a communication.
- **Legitimacy in fact**, or anything about an unprotected judgment her approvals rest on.
- **Plans the gate blocks, plans outside $E$, plans at the edge of the tolerance,** and any plan his forecasts keep
  inadmissible (the result's §4.4, *the limit*).
- **Anything early** in instance (ii), a rate, an event bound below one, the allowance a selection probability that
  does not vanish would cost C5, or the principal as a market; the result's §7 stands as written.

| step | first Lean target | what would count as its failing |
|---|---|---|
| 1. the margin rule | the support and near-best statements of Proposition M for a structure carrying $\omega$, $\bar g$, $\hat g$, $\pi$, with an inhabitant | $\vartheta_k$ is not expressible as a feature with a floored denominator for a menu of more than two plans, so that Lemma W cannot take it as a weight |
| 2. authority with a fixed tolerance | Proposition A from `menu_unbiased` on a sub-menu, then Proposition S and Lemma K | the sub-menu's sampled occasions do not meet `menu_unbiased`'s hypotheses when the slots outside $A^0$ are drawn finitely often |
| 3. the bridge | an instance of `Scoring` from the episode record with `Legit` the admissibility of what ran; Proposition Lg; `theorem1` on it | the declared evaluation rule of §4 c is rejected, or `V_illegit` cannot be met without changing what is recorded on legitimate histories |
| 4. C4 and C5 for the composed execution law | T1 (c) on $(\mathcal A^{\ne},\mathcal R^{\ne})$ with families by communication; C5's chain over a weighted sample | (u3) needs a weighted family whose weight is not a feature of the forecast day; or an exact model in which (u1) to (u5) hold and the conclusion fails |
| 5. the gate | the composed rule as a `Protocol` that `Complies`; the step of Proposition L from excluded candidates to charge $0$ | `maxCharge` over the remaining candidates is positive for a plan with non-positive rise under the truth |
| 6. a vanishing cost | the summation by parts of §7 (3) as a lemma on sequences | the two-sided bound at the scale of the weighted mass does not pass to the labelled sample at scale $o(P_n)$ |
