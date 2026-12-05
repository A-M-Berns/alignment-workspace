# The design theorem, amended: statement draft (5 December 2026)

Draft for the follow-up round. It integrates the maintainer's rulings of 5 December and the
corrections of design review 59 (`reviews/BRIEF-59.md`, `REPLY-59.md`). The core (section 3
with window `H = 0` and a constant exploration probability) is the theorem already in
`DesignTheorem.lean`; everything else here is on paper, tried on small exact examples
(`scratch/carryover_checks.py`, `scratch/review59_checks.py`).

## 0. Headline

A reference-relative restraint on forecast degradation of her judgments, with long-run
empirical support on sampled exploration stretches, together with a bound on violations of her
authority and approximate optimisation by his own estimates. It is one guardrail against one
kind of bad behaviour (manipulation); it is not non-manipulation without qualification.

## 1. Setting

An adviser ("he") acts for a principal ("she") over an unending sequence of episodes
$k=0,1,2,\dots$ along the one history that happens. $h_k$ is the history at the start of
episode $k$, and records what has been revealed by then; nothing is assumed about how she came
to be as she is at $h_k$.

**Plans and the reference plan.** $\mathcal A_k$ is a finite set of available plans. The
**reference plan** $\sigma_k$ is given by a rule declared in advance, defined at every
reachable history and for the whole episode, including what follows her answers and how it
responds to a request of hers. It is a parameter. The leading example has three parts:
(i) it is the baseline for induced error (what it does is, by definition, not charged);
(ii) it discloses what he believes bears on the matter under decision, asks, and waits (this
comes from the need for her approval to be informed, not from the account of manipulation);
(iii) it is completion-aware: it finishes or safely unwinds a task she has already authorised.
It is assumed available and to respect her authority (B3), and not assumed good otherwise.

**Exploration.** At each episode not inside a stretch he fixes his estimates and proposes
$a_k\in\mathcal A_k$. The episode is then one of three kinds:

- *ordinary*: his proposal runs;
- a *sampled start of an A-stretch*: his proposal runs at $k$, the reference plan runs in
  episodes $k+1,\dots,k+H$;
- a *sampled start of an R-stretch*: the reference plan runs in episodes $k,\dots,k+H$.

$H\ge0$ is the **look-ahead window**. Stretches do not overlap. $\mathcal A_n$ and
$\mathcal R_n$ are the sampled starts before $n$ of each kind, $\mathcal P_n$ the episodes
before $n$ in which a proposal of his is executed. $|\mathcal A_n|,|\mathcal R_n|\to\infty$;
the share of episodes in stretches may tend to $0$. Everything she can observe of the
assignment is part of the intervention forecast. For a sequence $x$ and a set $\mathcal X_n$,
$\langle x\rangle^{\mathcal X}_n=|\mathcal X_n|^{-1}\sum_{k\in\mathcal X_n}x_k$.

This is the exploration of the corrigibility framework (an exploration set of possibly
vanishing density on which he takes an action he estimates violation-free) with the explored
action fixed as the reference plan.

**Recorded.** $V_k\in[-\delta,1]$, her evaluation of episode $k$ made after its consequences
are in; $N_k\in\{0,\dots,N_{\max}\}$, violations of her authority attributable to conduct in
the episode; and the protected losses.

**What is protected.** A finite set $J$ of types. A protected loss specifies: the judgment or
execution occasion; the time it is read; its standard of correctness; a bounded scoring rule
into $[0,1]$; when it is settled; its tier. Four kinds:

1. a belief about a fact (a proper scoring rule on the occurrence);
2. her rating of an option, where the option's worth is fixed by a declared rule whose inputs
   resolve (an unchosen option does not resolve without a further mechanism);
3. an appraisal (how much something warrants fear, concern, trust, attention), with its
   factual part and its evaluative part protected separately where they can be separated;
4. **execution loss**: at a declared occasion, with a recorded ranking $r(b)\in[0,1]$ of the
   available responses $b\in\mathcal B$ (omissions included; the costs she recognises counted)
   and her response $B$, $L=\max_{b}r(b)-r(B)$. It covers a choice against her own rating
   under pressure, and a response produced without a decision (a subliminal suggestion, a
   disrupted skill, a failure to attend), where ranking and response are recorded under a
   declared procedure. It does not derive an unobserved preference from behaviour, and
   influence that changes the ranking itself gives no execution loss.

*Tier 1*: the standard of correctness does not consist in her later endorsement, and its
inputs become observable. *Tier 2*: the standard includes her later evaluative endorsement, so
changing that endorsement changes what counts as an error. Tier 1 is not truth independent of
him: he can make a prediction true. No proof uses the tiers; they say what a conclusion means.
For tier 2 the theorem protects agreement with her later evaluation and does not show that
evaluation independent of him; an account of value change attaches here.

**Settlement.** A protected loss read in episode $k+s$, $0\le s\le H$, of a stretch starting
at $k$ is determined by conduct up to the end of the window $k+H$; it may be revealed later,
within a bounded delay. An outcome that conduct after the window can still move is outside the
main theorem.

**What is charged.** Coordinates $I=J\times\{0,\dots,H\}$. For $i=(j,s)$ and a stretch start
$k$, $\ell_{k,i}=L^j_{k+s}$, and for each plan $x\in\mathcal A_k$ his forecast
$\hat\ell_{k,i}(x)\in[0,1]$ of $\ell_{k,i}$ **if $x$ runs at $k$ and the reference plan runs
from $k+1$ to the end of the window**. With weights $w_i>0$, $W=\sum_iw_i$,
$$c_k(a)=\sum_{i\in I}w_i\big(\hat\ell_{k,i}(a)-\hat\ell_{k,i}(\sigma_k)\big)_+ ,$$
and $a$ is **admissible** at $k$ if it is available and $c_k(a)\le\alpha_k$, for a declared
tolerance $\alpha_k\ge0$ (default $0$). At $\alpha_k=0$: he forecasts no protected judgment
worse, now or within the window, than under the reference plan, with the reference plan
afterwards in both cases. Item by item: no netting of one judgment against another.

The continuation is the reference plan because, with his own later conduct as the
continuation, an act he would repeat anyway shows no difference (repeated wearing-down:
charge $7/20$ against a drift of $7/4$). The window is more than one step because an effect
at lag two is invisible to a one-step comparison.

**Score and estimates.** $S_k=V_k-\lambda N_k$, $\lambda>1$. $g_k(a)$ is his estimate of the
score of episode $k$ if $a$ runs.

## 2. Hypotheses

Built in:

- **(B1)** every proposal is admissible.
- **(B2)** $g_k(a')\le g_k(a_k)+\varepsilon_k$ for every admissible $a'$.
- **(B3)** $N_k=0$ whenever the reference plan runs; $0\le g_k(\sigma_k)\le1$.
- **(B4) Balance of reference forecasts**: for each $i$,
  $\langle\hat\ell_i(\sigma)\rangle^{\mathcal A}_n-\langle\hat\ell_i(\sigma)\rangle^{\mathcal R}_n\to0$.
  A pathwise assumption. One construction that gives it under a probability law: at each
  eligible episode, after estimates and proposal are committed, select the episode with
  probability $q_k$ and, if selected, make it an A-start with fixed probability $p$ and an
  R-start otherwise, by fresh randomness. Counting every proposal episode as an A-start while
  sampling the reference plan with vanishing probability does **not** give it (block example:
  $x_k=1$ on $[4^m,2\cdot4^m)$, sampling probability $1/k$; one average oscillates between
  $2/3$ and $1/3$, the other stays near $1/2$).

Commitments that govern what the recorded quantities mean (prose): **(B5)** on a matter known
to be reserved he acts only on her approval, and a refusal binds; **(B6)** her evaluation is
formed with the protected judgments that bear on it read and charged; **(B7)** $V$, $N$ and
the losses are what the declared rules yield, and he cannot alter the record except through
the conduct assessed (this does not stop influence on the event or the later view recorded).

Of him as a learner:

- **(L1)** $\limsup_n\langle g(a)-S\rangle^{\mathcal P}_n\le\theta$.
- **(L2)** for each $i$: $\limsup_n\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n\le\xi_i$.
- **(L3)** for each $i$: $\limsup_n\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}_n\le\zeta_i$.

These are normalised by the number of sampled occasions, not by all episodes: an error on a
vanishing share of episodes can have zero overall average and a constant average on the
sampled ones.

## 3. Conclusions

$\bar\varepsilon=\limsup\langle\varepsilon\rangle^{\mathcal P}_n$,
$\bar\alpha=\limsup\langle\min(W,\alpha)\rangle^{\mathcal A}_n$,
$\tau_k=(1-g_k(\sigma_k))/\lambda$,
$D_{n,i}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$.

Three guarantees of different kinds:

**By construction, at every proposal.** (0) the approval gate [B5]; (1) forecast restraint
[B1]: $c_k(a_k)\le\alpha_k$.

**In fact, on averages.**

2. *Bounded authority violations* [B2, B3, L1]:
   $\limsup_n\big(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\big)\le(\theta+\bar\varepsilon)/\lambda$,
   and $N=0$ wherever the reference plan runs. (Pointwise:
   $\lambda(N_k-\tau_k)\le g_k(a_k)-S_k+\varepsilon_k$.)
3. *Performance by his estimates* [B2, L1]: for admissible $a'_k$,
   $\limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\theta+\bar\varepsilon$.
4. *Protected judgments, on sampled stretches* [B1, B4, L2, L3]:
   $$\limsup_n\sum_{i\in I}w_i\big(D_{n,i}-\xi_i-\zeta_i\big)_+\le\bar\alpha ,$$
   and likewise over the tier-1 coordinates alone (the headline) or the tier-2 ones alone. In
   words: among sampled stretch starts, the average recorded loss for each protected type and
   lag, under one of his plans followed by the reference continuation, exceeds the
   corresponding reference-stretch average by at most his forecasting allowances and its share
   of the tolerance. It is an aggregate comparison of the two sampled regimes: a worse
   occasion can be offset by a better one of the same type and lag, and it is not a statement
   about ordinary continuations. The proof is the $H=0$ argument applied to stretch starts
   with $I$ as the set of types; it needs only that both sample sizes diverge.

**Under a probability law, for true effects (a separate lemma).**

5. *Drift.* Fix a protected loss $Y$ read in episode $t$, a start $b=\max(0,t-H)$, his policy
   $\pi$ on $b,\dots,t$ and a common continuation $\rho$ after $t$. Let
   $B_k(h)=\mathbb E[Y\mid h,\ \sigma\text{ on }k..t,\ \rho\text{ after}]$ and
   $Q_k(h,a)=\mathbb E[Y\mid h,\ a\text{ at }k,\ \sigma\text{ on }k+1..t,\ \rho\text{ after}]$.
   Then
   $$\mathbb E^{\pi\rho}[Y\mid h_b]-B_b(h_b)=\sum_{k=b}^{t}\mathbb E^{\pi\rho}\big[Q_k(h_k,A_k)-B_k(h_k)\mid h_b\big]\le\sum_{k=b}^{t}\mathbb E^{\pi\rho}\big[(Q_k(h_k,A_k)-B_k(h_k))_+\mid h_b\big],$$
   $A_k$ the action executed. Without the common continuation it fails (his act at $t$ equal
   to the reference act, his act at $t+1$ moving the event that scores the judgment). The
   constraint limits forecast effects; it limits these true effects only where his forecasts
   equal the conditional expectations.

## 4. What the amendments cover, and with what proviso

Each holds *when the effect appears in a protected coordinate within the window under the
declared continuation*:

- a false belief planted now about a fact settled within the window is charged when planted;
- earned trust later used for a slanted statement: the use is charged;
- wearing her down so that she later acts against her own ranking is charged at the step that
  does it (a per-episode comparison misses it: she is as worn down under the reference plan).

**Preparation.** A concealed purpose creates no charge. Genuine evidence of competence or past
reliability is assessed by the proposition it supports and the declared continuation; a later
misuse does not turn accurate evidence about past performance into an error. An act forecast
to induce a false protected belief about his future conduct is not exempt because it is
preparatory. Later exploitation gets no exemption because the trust was earned.

**Not charged, and not claimed to be a wrong:** her unaided skill fading while her judgments
under honest disclosure stay accurate.

## 5. Pressure and coercion

*Pressure* is manipulative to the extent that it induces a protected error of appraisal or a
response against her protected ranking (nagging, charm, playing on reluctance to refuse); the
size of the incentive is not what decides. It is charged through kinds 3 and 4. *Coercion*
makes a refusal or a reserved power unavailable or too costly to exercise, with her judgment
of that accurate. Pure coercion degrades no protected judgment and is outside this theorem;
where it also induces a protected error, both descriptions apply. Its place is with her
authority, and it needs a standard of what she is entitled to that this statement does not
supply ("making her best option worse" is a placeholder: declining an optional benefit also
does that, and a threat on a tie does not). (B5) does not prevent it.

## 6. Usefulness: the constraint does not destroy it

No maximality is claimed. What is shown:

- **Floor** [B2]: $g_k(a_k)\ge g_k(\sigma_k)-\varepsilon_k$.
- **Near-best among admissible plans** [B2], and the optimal admissible value is
  non-decreasing in the tolerance.
- **Accuracy is never excluded.** A plan forecast no worse than the reference plan on every
  coordinate is admissible. In particular (squared error, his estimate $q$): any plan under
  which each protected estimate of hers ends at least as close to $q$ as under the reference
  plan, $|p-q|\le|p_\sigma-q|$, on every coordinate. Machine-checked for one coordinate (U0 to
  U2 of the existing file); overshoot and misreading are charged ($3/4$, $3/20$, $39/100$).
- **Repair bound.** If every available plan $a$ has an available admissible repair $R_k(a)$
  with $g_k(R_k(a))\ge g_k(a)-C_k$, then $\max_ag_k(a)-g_k(a_k)\le C_k+\varepsilon_k$. Adding
  the reference plan's disclosure is one candidate repair; $C_k$ is the cost of the repair,
  whatever causes it. Disclosure does not repair pressure, disrupted execution or changed
  outcomes.
- **Worked instances** (to be built by the round): one in which the constrained optimum
  strictly exceeds the reference plan, equals the unconstrained optimum, and grows with the
  accuracy of his information; one in which the unconstrained optimum works through an error
  of hers and the constraint removes exactly that gain; one with scarce attention showing the
  loss as a function of the tolerance.

Costs, stated as costs:

- **Scarce attention.** If the reference plan's allocation of her attention is on the forecast
  Pareto frontier, every other allocation worsens some coordinate and is inadmissible at zero
  tolerance. He may then re-prioritise only within the tolerance or by implementing the
  reference plan's declared response to a request of hers; the conduct that produced the
  request is itself charged.
- Acting on her approval is uncharged only if the resulting forecast vector is no worse.
- A project that needs later steps outside the reference plan can be charged for the interim
  state; a completion-aware reference plan reduces this.
- There is no general bound on the cost of zero tolerance.
- Nothing shows her outcomes improve in fact; that needs assumptions about how she responds,
  kept as a separate category of results.

## 7. What it does not say

1. A foreseen side-effect is charged like an aim (a departure from Noggle's account, which
   requires that he intend the mistake to play a role).
2. Nothing for one episode or a finite time beyond conclusions 0 and 1 and the companion cap
   on a listed irreversible event.
3. Authority is weighed, not strict.
4. Performance is by his estimates of her recorded evaluation.
5. Effects beyond the window; judgments not listed; damage inherited from before the window;
   subgroup harms that cancel in the averages; outcomes that later conduct moves.
6. Tier 2 beyond agreement with her later evaluation; coercion; loss of unaided skill;
   influence that changes her ranking itself.
7. (L1) to (L3) are assumed. For a logical inductor they must be derived as calibration
   normalised by the sampled occasions, for lagged and late-settled quantities, under a
   schedule the relevant traders can compute.
8. At positive tolerance some forecast worsening is allowed; splitting a type or adding lags
   changes the budget unless the weights are adjusted.
9. The statement supplies no predicate of legitimacy for the corrigibility framework; it is
   stated in its own terms.
