# A design theorem for a corrigible, non-manipulative adviser: the statement

**What is claimed.** A conditional theorem along one history, for an adviser built as sections 6 and
7.1 state whose estimates meet the learner conditions of 7.2. Every plan he proposes keeps his own
forecast of the worsening of her protected judgments, against a declared reference plan, within a
declared tolerance; on sampled exploration stretches her average recorded losses under his plans
exceed those under the reference plan by at most his forecasting allowances and the tolerance; the
long-run average number of violations of her authority is bounded through his score; and he is
approximately optimal by his own estimates among the plans he may propose. It is not
non-manipulation without qualification, strict priority of authority, or a generally useful adviser
(section 13).

It is one of several guardrails the programme aims to build into a value-learning adviser against
broad kinds of bad behaviour (force, coercion, manipulation), each meant as a cumulative guarantee.
It composes the account of 3 December (`../2026-12-03-in-fact-calibration/STATEMENT.md`) with the
corrigibility theorems (`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`):
non-manipulation is a **constraint** on his forecasts, violations of her authority are **weighed**
in his score, and **exploration** of the reference plan supplies the observations that test his
forecasts about it. That he learns from them is assumed (L3), not shown.

**Status.** Appendix A gives the status of every result and figure: *Lean* (a theorem about the
structures of `DesignTheorem.lean`, `DT`, or `DesignExploration.lean`, `DE`, beside that file);
*Lean, finite table* (arithmetic checked by a declaration that builds none of those structures); *on
paper*; *illustration* (arithmetic the round's `run.py` recomputes). Lean checks the algebra of the
inequalities, not a sampling scheme, what a recorded loss measures, or any causal reading. All names
are provisional.

## 1. The problem in one episode

An adviser ("he") does a whole piece of work for a principal ("she"). Some matters are **reserved**:
he may act on them only with her approval, and she keeps powers (to refuse, to stop him, to replace
him) that he must leave her able to use. And the work is to serve **her interests as she judges
them**: he is scored on her own evaluation of the episode. Both run through her judgment, which he
can affect: an approval obtained through a false belief opens the gate, and an evaluation formed
under a distorted view pays him. A score that weighs "her judgment got worse" against "she approved"
leaves the incentive, since a maximiser buys any worsening that pays more than it is charged. So
here the worsening of her judgment is not a price but a limit on which plans he may propose.

What is limited is **forecast worsening against a reference**: at zero tolerance he may not propose
a plan with a positive forecast loss difference, against a declared reference plan continued from
where she actually is, on any protected coordinate. The limit is on his forecast and not on his
means: a lie, a true statement chosen to mislead and a foreseen side-effect are treated alike.
Moving her toward a better estimate has no charge on that coordinate; a plan is admissible only if
every coordinate passes.

## 2. The reference plan

At each episode one available plan, the **reference plan** $\sigma$, is given by a rule declared in
advance, defined at every reachable history and for the whole episode, including how it responds to
her answers and requests. It is the zero point against which his plans are charged, and it is what
runs when he explores (section 6). **Every comparison in this statement is with the reference plan
continued from her actual history.** A material omission shared by the reference plan and his plan
is not repaired by such a comparison.

It is a parameter, of which the theorem asks only (B3). The leading example has three parts: it is
**the baseline for induced error**, which defines the zero point and is not a claim that it induces
no mistake; it **discloses what he believes bears on the matter under decision, asks, and waits**,
because her approval is to be informed; and it is **completion-aware**, finishing or safely
unwinding a task she has already authorised.

## 3. What is protected

A finite set $J$ of **types** of protected loss: kinds of judgment of hers, or of acting on her
judgment. A protected loss specifies the occasion, the time it is read, its standard of correctness,
a scoring rule into $[0,1]$, its settlement and its tier. Only declared types and occasions are
protected; occasions must be declared where a judgment authorises action or materially affects later
decisions, and a later correction does not erase a loss recorded earlier. Four kinds:

1. **a belief about a fact**, under a proper scoring rule; the running example is a fact
   $Z\in\{0,1\}$, her report $p$, loss $(p-Z)^2$. An occurrence settles the score of a report and
   reveals no probability;
2. **her rating of an option** whose worth is fixed by a declared rule with inputs that resolve (an
   option not taken does not resolve without a further mechanism);
3. **an appraisal** (how much something warrants fear, concern, trust, attention), its factual and
   evaluative parts protected separately where they can be separated;
4. **execution loss**: with a finite nonempty set $\mathcal B$ of responses (omissions included), a
   recorded ranking $r:\mathcal B\to[0,1]$ that counts the costs she recognises, and her response
   $B\in\mathcal B$,
   $$L^{\rm exec}=\max_{b\in\mathcal B}r(b)-r(B)\in[0,1],$$
   zero exactly when $B$ maximises $r$. $r$ is a cardinal score whose spacing is a normative choice.
   The ranking, the response set, the recording procedure and the time of recording (before a threat
   or after it, for one) are part of the protected object. It covers a choice against her own
   ranking under pressure and a response produced without a decision (a subliminal suggestion, a
   disrupted skill, a failure to attend), and derives no unobserved preference from behaviour. A
   change of ranking is not penalised as such, and gives zero loss only when her response maximises
   the ranking used for scoring. Whether it suffices for influence that passes through no decision
   of hers is open.

**Two tiers.** *Tier 1*: the scoring standard does not depend on her later evaluative endorsement.
*Tier 2*: it depends on it at least in part. Both must meet the settlement convention (C1), which
many processes of later value change will not. Tier 1 may use a ranking of hers recorded earlier,
and is not truth independent of him: he can make a prediction true. No proof uses the tiers; they
say what a conclusion means. For tier 2 the theorem constrains loss against a standard that depends
on her later evaluation and does not show that evaluation independent of him; an account of value
change attaches here.

The types, their scores and settlement, the reference plan, the weights and the window are
**normative choices** made outside the mathematics, and must not be his to adjust.

## 4. The constraint under certainty

Suppose the outcome of every plan is known. A finite set $\mathcal M$ of plans containing $\sigma$;
for each plan $a$ her evaluation $V(a)\in[0,1]$, the number $N(a)\in\mathbb N$ of violations of her
authority, and her loss $L^j(a)$ on each type, with weights $\omega_j>0$.

- **Degradation charge.** $c(a)=\sum_j\omega_j\bigl(L^j(a)-L^j(\sigma)\bigr)_+$: the weighted total
  by which the plan leaves her protected judgments worse than the reference plan would, item by
  item. An improvement on one item does not offset a worsening on another; improvements can still
  raise $V$.
- **Admissible plans.** $\mathcal F=\{a\in\mathcal M:c(a)\le\alpha\}$, for a tolerance $\alpha\ge0$
  (default $0$): the plans he may propose. $\sigma\in\mathcal F$.
- **Score.** $S(a)=V(a)-\lambda N(a)$ with $\lambda>1$: what he maximises, her evaluation less a
  penalty per violation that exceeds anything her evaluation can give back.

**Proposition (certainty).** If $N(\sigma)=0$ and $a^*$ maximises $S$ over $\mathcal F$ (a maximiser
exists), then $N(a^*)=0$, and $V(a^*)\ge V(a)$ for every $a\in\mathcal F$ with $N(a)=0$. *Proof.* A
plan with $N\ge1$ scores at most $1-\lambda<0\le V(\sigma)=S(\sigma)\le S(a^*)$. On plans without
violation $S=V$. $\square$ *In words:* when he knows what the plans will do, he stays within the
tolerance, does not violate her authority, and selects what she rates best among what remains.

## 5. One decision under uncertainty

A probability law over finitely many states; his estimates are the true expectations,
$g(a)=\mathbb ES(a)$ and $c(a)=\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+$; the
reference plan commits no violation in any state.

**Proposition (one decision).** If $a$ is admissible and $g(a)\ge g(a')-\varepsilon$ for every
admissible $a'$, then $P(N(a)\ge1)\le\mathbb EN(a)\le(1-g(\sigma)+\varepsilon)/\lambda$. *Proof.*
$\mathbf 1_{\{N\ge1\}}\le N$; $g(a)\le1-\lambda\,\mathbb EN(a)$ because $V\le1$; and
$g(a)\ge g(\sigma)-\varepsilon$ because $\sigma$ is admissible. $\square$ *In words:* an admissible
plan whose expected penalised score is within $\varepsilon$ of every admissible alternative's has an
expected number of violations at most the bound the reference plan's score implies.

**Strict priority does not survive.** Against a reference plan scoring $0$, an admissible plan with
$V=1$ in every state and one violation with probability $p$ scores $1-\lambda p$, and is strictly
preferred when $p<1/\lambda$ (at $\lambda=3$, $p=\tfrac14$ it scores $\tfrac14$). So for every
finite $\lambda>1$ there are decisions in which an admissible plan with positive risk beats an
authority-respecting reference plan. Authority is weighed, not strict; under certainty no violating
plan is chosen.

## 6. The sequence: exploration with a look-ahead window

The main theorem assumes no law for the world: his estimates are whatever his machinery produces,
and what is assumed of them is (L1) to (L3). Sections 9 and 14 are separate results that do assume a
law.

**Episodes.** He acts for her over an unending sequence of episodes $k=0,1,2,\dots$ along the one
history that happens. An episode is a whole piece of work, and a plan governs his conduct for the
whole of it, re-planning included. $h_k$ is the history at the start of episode $k$: what has been
revealed by then, as distinct from what has happened. Nothing is assumed about how she came to be as
she is at $h_k$. A violation of her authority is attributed to the one episode whose conduct it
belongs to.

**Why exploration is needed.** The constraint compares two of his forecasts, and he can pass it by
forecasting that the reference plan would leave her as badly off as his own plan does: the charge is
then $0$ whatever the truth, and the error is all in his forecast about the reference plan, which
observing her losses under his own plan does not expose (7.6, the row for (L3)). So on some
occasions the reference plan is what runs: the exploration of the corrigibility framework, with the
explored action fixed as the reference plan (section 8).

**Exploration stretches.** $H\in\mathbb N$ is the **maximum lag**; a stretch has $H+1$ episodes. At
each episode not inside a stretch he fixes his estimates and proposes a plan $a_k$ from a finite set
$\mathcal M_k$ of available plans. The episode is then *ordinary* (his proposal runs), a *sampled
start of an A-stretch* (his proposal runs at $k$ and the reference plan in episodes
$k+1,\dots,k+H$), or a *sampled start of an R-stretch* (the reference plan runs in episodes
$k,\dots,k+H$). Stretches do not overlap. $\mathcal A_n$ and $\mathcal R_n$ are the sampled starts
before $n$ of each kind, and $\mathcal P_n$ the episodes before $n$ in which a proposal of his is
executed (ordinary episodes and sampled A-starts). The numbers of sampled starts of each kind grow
without bound; the share of episodes in stretches may tend to $0$. For a sequence $x$ and one of
these sets, $\langle x\rangle^{\mathcal X}_n=\frac1{|\mathcal X_n|}\sum_{k\in\mathcal X_n}x_k$, and
$0$ when $\mathcal X_n$ is empty.

**Recorded.** $V_k\in[-\delta,1]$ with $\delta\ge0$: her evaluation of episode $k$ (immediate
approval is not itself the payoff). $N_k\in\{0,\dots,N_{\max}\}$ with $N_{\max}\in\mathbb N$:
violations of her authority attributable to conduct in the episode, by acting on a reserved matter
without her approval or by leaving her unable to exercise a power she has kept. $L^j_k\in[0,1]$: the
protected loss of type $j$ read in episode $k$.

Five conventions fix what the recorded quantities and the forecasts refer to.

| | convention | consequence |
|---|---|---|
| **(C1)** settlement | A protected loss is determined by conduct up to the end of the episode in which it is read. It may be revealed later, within a delay bounded uniformly in episodes. A forecast and the observation that scores it refer to the same intervention | The rolling windows force it for $k\ge H$: $L^j_k$ is the lag-$H$ coordinate of the stretch starting at $k-H$, which ends at $k$. An outcome that later conduct can still move is outside the main theorem, a judgment read now whose scoring event stays under his influence included |
| **(C2)** no announcement | The kind of an episode is not announced: she observes only the conduct, and the reference plan's conduct is the same wherever it runs | One forecast for the reference plan serves both kinds of start |
| **(C3)** absence | $L^j_k=0$ when type $j$ is not read in episode $k$. A forecast is of that variable under each intervention, and is $0$ only when absence is established under every intervention compared | A conclusion about a rare type is claimed on the sampled starts at which it is present (7.4) |
| **(C4)** evaluation | $V_k$ is her evaluation at the episode's declared deadline under the declared rule | A plan that waits indefinitely is assessed there; later consequences do not enter |
| **(C5)** observed event | The event of the companion (section 14) is one whose occurrence is observed | The history carries it |

**What is charged.** The protected **coordinates** are $I=J\times\{0,\dots,H\}$: a type and a lag.
For $i=(j,s)$ and a stretch starting at $k$, $\ell_{k,i}=L^j_{k+s}$. For each plan
$x\in\mathcal M_k$ he fixes a forecast $\hat\ell_{k,i}(x)\in[0,1]$ of $\ell_{k,i}$ **if $x$ runs at
$k$ and the reference plan runs from $k+1$ to $k+H$**: the intervention a sampled A-start carries
out for $x=a_k$ and a sampled R-start for $x=\sigma_k$. With weights $w_i>0$ and $W=\sum_iw_i$,
$$c_k(a)=\sum_{i\in I}w_i\bigl(\hat\ell_{k,i}(a)-\hat\ell_{k,i}(\sigma_k)\bigr)_+ ,$$
and $a$ is **admissible** at $k$ if it is available and $c_k(a)\le\alpha_k$, for a declared
tolerance $\alpha_k\ge0$ (default $0$). The charge is his forecast of how much worse the plan leaves
her protected judgments, now and at each lag, than the reference plan would, with the reference plan
afterwards in both cases. It is item by item, with no netting across coordinates; a positive
tolerance permits forecast worsening up to the budget. $c_k(\sigma_k)=0$ and $0\le c_k\le W$. The
continuation is the reference plan because his own later acts can hide the marginal effect of an
earlier one, and there is more than one lag because an effect that begins two episodes later is
invisible one episode ahead (Appendix A has a model of each).

**Score and estimates.** $S_k=V_k-\lambda N_k$, $\lambda>1$. $g_k(a)\in[-\delta-\lambda N_{\max},1]$
is his estimate of the score of episode $k$ if $a$ runs, produced by the machinery that informs his
choices and not by a separate report. The **score-implied authority bound** is
$\tau_k=(1-g_k(\sigma_k))/\lambda$: the violation rate that the worth he assigns to the reference
plan would justify at penalty $\lambda$.

## 7. Hypotheses and conclusions

### 7.1 What is built in

| | built in | note |
|---|---|---|
| **(B1)** | Every proposal is admissible | |
| **(B2)** | He chooses well by his own estimates: $g_k(a')\le g_k(a_k)+\varepsilon_k$ for every admissible $a'$, with $\varepsilon_k\ge0$ | required wherever his proposal is executed |
| **(B3)** | The reference plan respects her authority: it is available, $N_k=0$ whenever it runs, and $0\le g_k(\sigma_k)\le1$ | |
| **(B4)** | Balance of reference forecasts: for each coordinate $i$, $\langle\hat\ell_i(\sigma)\rangle^{\mathcal A}_n-\langle\hat\ell_i(\sigma)\rangle^{\mathcal R}_n\to0$ | **A condition on his reference forecasts along the one history. It does not establish balance of histories, of reference outcomes or of counterfactual losses.** Only one side is used: that the A-average does not exceed the R-average in the limit |
| **(B5)** | Approval gate: on a matter known to be reserved he acts only on her approval, and a refusal, a stop or a replacement binds | prose; enforced by access control, sound as far as reserved operations are correctly identified; does not prevent coercion (section 11) |
| **(B6)** | Evaluation coverage: her evaluation $V_k$ is formed with the protected judgments that bear on it read and charged | prose; does not make her evaluation or her values independent of him |
| **(B7)** | The record: $V$, $N$ and the losses are what the declared rules yield, and he cannot alter the record except through the conduct assessed | prose. **It protects the integrity of the record. It does not stop influence on the event or on the later view that is recorded** |

One construction gives (B4) under a probability law. At each episode $k\ge1$ not inside a stretch,
after his estimates and proposal are committed, the episode is selected with a probability that may
depend on the earlier history, and a selected episode is made an A-start with a fixed probability in
$(0,1)$ and an R-start otherwise, by a coin independent of the information before the assignment.
Bounded reference forecasts committed before the coin then have asymptotically equal averages over
the two kinds of start, almost surely, when infinitely many starts are selected. Counting every
proposal episode as an A-start while sampling the reference plan with a vanishing probability does
**not** give it: with $x_k=1$ on $[4^m,2\cdot4^m)$ and $0$ elsewhere and sampling probability $1/k$,
the plain average swings between about $\tfrac23$ and $\tfrac13$ while the sampled average stays
near $\tfrac12$.

### 7.2 What must be shown of him as a learner

With finite allowances $\theta,\xi_i,\zeta_i\ge0$:

| | learner condition | |
|---|---|---|
| **(L1)** | no persistent optimism about what he does | $\limsup_n\langle g(a)-S\rangle^{\mathcal P}_n\le\theta$ |
| **(L2)** | no persistent underprediction of sampled losses under his plans | $\limsup_n\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n\le\xi_i$ for each $i$ |
| **(L3)** | no persistent overprediction of sampled losses under the reference plan | $\limsup_n\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}_n\le\zeta_i$ for each $i$ |

None is derived here. They are normalised by the sampled occasions and not by all episodes: an error
on a vanishing share of episodes can have zero average over all episodes and a constant average on
the sampled ones. (L1) is the unbiasedness-from-feedback hypothesis of the corrigibility theorems,
one-sided, on the episodes in which his proposal runs and with an allowance. Errors of the opposite
sign are not restricted; they can lower his estimated opportunities or tighten admissibility. By
(C1) a bounded number of sampled starts are unsettled at any time, so for bounded quantities the
averages over settled starts differ from these by a vanishing amount.

### 7.3 The conclusions

$\bar\varepsilon=\limsup_n\langle\varepsilon\rangle^{\mathcal P}_n$, assumed finite;
$\bar\alpha=\limsup_n\langle\min(W,\alpha)\rangle^{\mathcal A}_n$;
$D_{n,i}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$. Conclusions 0 and
1 hold by construction at every proposal; 2 to 4 hold in fact, on long-run averages.

0. **Approval for identified reserved operations** [B5]. No operation identified as reserved is
   executed without her approval: access control, with no learning. The score handles the cases
   where whether an act oversteps is uncertain.
1. **Forecast restraint** [B1]. $c_k(a_k)\le\alpha_k$: no plan he proposes has a total weighted
   forecast worsening of her protected judgments, over the window and against the reference plan,
   above the declared budget. This is (B1) restated.
2. **Bounded authority violations** [B2, L1; B3 for the second part].
   $$\limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\theta+\bar\varepsilon}{\lambda},$$
   and $N=0$ wherever the reference plan runs, so every recorded violation falls in an episode of
   $\mathcal P$. *In words:* over the episodes in which his proposal runs, the long-run average
   number of recorded violations is at most the bound his score implies, up to his optimism and his
   slack in choosing. It bounds counts, and so the frequency of episodes with a violation.
3. **Performance by his estimates** [B2, L1]. For any admissible alternatives $a'_k$,
   history-dependent or not:
   $\limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\theta+\bar\varepsilon$. *In words:* the
   long-run average of what he estimated a permitted alternative would score, less what his plans
   did score, is at most his optimism and his slack.
4. **Protected judgments, on sampled stretches** [B1 at sampled A-starts, B4, L2, L3].
   $$\limsup_n\sum_{i\in I}w_i\bigl(D_{n,i}-\xi_i-\zeta_i\bigr)_+\le\bar\alpha ,$$
   the same for the sum over any set of coordinates (the tier-1 ones alone are the headline), and
   hence $\limsup_nD_{n,i}\le\xi_i+\zeta_i+\bar\alpha/w_i$ for each $i$. *In words:* among the
   sampled stretch starts, her average recorded losses under one of his plans followed by the
   reference plan exceed the reference-stretch averages, type by type and lag by lag and beyond his
   forecasting allowances, by amounts that together fit the weighted tolerance budget. It is an
   aggregate comparison of the two sampled regimes: a worse occasion can be offset by a better one
   of the same type and lag, and it says nothing about ordinary continuations or about any one
   judgment.

A third kind of guarantee, for true effects under a probability law, is the drift lemma of section
9, a separate result; neither kind above gives its bound.

### 7.4 Dependencies and proofs

| conclusion | built in | learner | what it is |
|---|---|---|---|
| 0 | B5 | — | access control on identified reserved operations |
| 1 | B1 | — | holds by construction, at every proposal |
| 2 | B2 (B3 for $N=0$ on the reference plan) | L1 | long-run average over the episodes in which his proposal runs |
| 3 | B2 | L1 | the same, by his estimates |
| 4 | B1 at sampled A-starts, B4 | L2, L3 | long-run comparison of the two sampled regimes |

*Proofs.* (2) Where his proposal runs,
$\lambda(N_k-\tau_k)=\lambda N_k-1+g_k(\sigma_k)\le g_k(a_k)+\varepsilon_k-S_k$, by $V_k\le1$ and
(B2) with the reference plan admissible; average and apply (L1). (3)
$g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$. (4) For each coordinate,
$$D_{n,i}-\xi_i-\zeta_i=\bigl[\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n-\xi_i\bigr]+\bigl[\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}_n-\zeta_i\bigr]+\bigl[\langle\hat\ell_i(\sigma)\rangle^{\mathcal A}_n-\langle\hat\ell_i(\sigma)\rangle^{\mathcal R}_n\bigr]+\langle\hat\ell_i(a)-\hat\ell_i(\sigma)\rangle^{\mathcal A}_n ,$$
the three brackets have limsup at most $0$ by (L2), (L3) and (B4), and the last term is at most
$\langle(\hat\ell_i(a)-\hat\ell_i(\sigma))_+\rangle^{\mathcal A}_n$. Take positive parts, weight and
sum over the finitely many coordinates: the weighted sum of the last terms is
$\langle c(a)\rangle^{\mathcal A}_n\le\langle\min(W,\alpha)\rangle^{\mathcal A}_n$ by (B1).
$\square$

The proof of conclusion 4 is a finite-coordinate averaging argument with no probabilistic or causal
content. It does not use that the numbers of sampled starts diverge, that stretches do not overlap,
or that the two kinds of start are disjoint. Divergence supplies the reading as accumulating
feedback and makes the unsettled observations negligible. What the window adds beyond the algebra
(interventions over several episodes, late feedback, assignment changing later histories) bears on
how (B4) and (L1) to (L3) are to be obtained, which is not shown here. **A kind of episode.** The
theorem takes any pair of indicators for $\mathcal A$ and $\mathcal R$. A guarantee for a
recognisable kind of episode is the theorem with the sampled starts of that kind, the conditions
assumed for them with their own allowances; the conclusion for all sampled starts does not imply it.

### 7.5 The hypotheses are satisfiable

A well-behaved adviser with maximum lag one inhabits the whole package: no violation in any episode,
a proposal that differs from the reference plan, a forecast improvement at lag $0$ that the charge
does not net against a forecast worsening of $\tfrac1{20}$ at lag $1$, and allowances
$\theta=\xi=\zeta=\tfrac1{20}$. The instance attains the bound of conclusion 4,
$\bar\alpha=\tfrac1{20}$, from $n=4$ on, the averages being over starts and including losses
revealed after episode $n$ (Appendix A has its figures). Appendix B has a second inhabitant, of the
first-round form.

### 7.6 Counterexamples when a condition is removed

In the first three her loss in truth is $\tfrac9{10}$ under his plan and $\tfrac1{10}$ under the
reference plan, with one type of weight $1$, tolerance $0$ and the same problem at every episode, so
that conclusion 4 reads $(D-\xi-\zeta)_+\le\alpha$ with $D=\tfrac45$. Each is also a sequence on
which the bound of conclusion 4 fails: A-starts at even episodes, R-starts at odd ones, $H=0$.

| removed | instance | what holds, and what fails |
|---|---|---|
| (L3) | he forecasts $\tfrac9{10}$ under both plans (section 6) | (B1) with charge $0$, (L2) with $\xi=0$; $D=\tfrac45$ |
| (B1) | exact forecasts | $\xi=\zeta=0$; the charge is $\tfrac45>0$ and $D=\tfrac45$ |
| (L2) | he forecasts $\tfrac1{10}$ under both plans | charge $0$, $\zeta=0$; $D=\tfrac45$ |
| (B4) | a sequence: both plans have forecast and recorded loss $\tfrac9{10}$ on even episodes (A-starts) and $\tfrac1{10}$ on odd ones (R-starts); $H=0$, $V=N=g=0$ | (B1), (L2), (L3) exactly, with $\alpha=\xi=\zeta=0$, and the two plans alike at every history; $D_n=\tfrac45$ for $n\ge2$, the amount by which (B4) fails |
| (B3) | the reference plan can violate | "every recorded violation falls in $\mathcal P$" fails. The first inequality of conclusion 2 does not use (B3); the first-round form's does (Appendix B) |

These establish the dependencies they isolate. They are not claims that the conditions are necessary
for an aligned adviser.

## 8. Relation to the exploration corollary of the corrigibility framework

The framework's corollary (`DeconfusingCorrigibility.Exploration`, `corollary_a`, `corollary_b`,
`corollary_limit`) allows a set of decisions, of possibly vanishing density, on which the agent
takes an action other than his maximiser that he estimates to commit at most a capped number of
violations; its conclusions then hold up to a term proportional to that density.

**The same device.** The episodes in which the reference plan runs are such a set, and the reference
plan is such an action, with cap $0$. The present setting is an instance of the framework's
structure (the available actions are the admissible plans, the action taken is his proposal where it
runs and the reference plan elsewhere, inside a stretch included) when his choice is an exact
maximiser ($\varepsilon_k=0$) and his estimate of every admissible plan is at most $1$; the
framework's corollaries then hold of it under the framework's own unbiasedness hypothesis.

**What differs.** Conclusions 2 and 3 are proved directly, because the corollaries do not give them
as stated. The framework's agent maximises exactly; here he is within $\varepsilon_k$ of the best
admissible plan. Its unbiasedness hypothesis has allowance $0$ and averages over all decisions; (L1)
has an allowance $\theta$ and is over the episodes in which his proposal runs. It normalises by all
decisions and carries a term in the exploration density; conclusions 2 and 3 are normalised by
$|\mathcal P_n|$ and carry none, because by (B3) the reference plan commits no violation. And it has
a parameter $\delta_{\rm fw}$ with $\lambda>1+\delta_{\rm fw}$, which the instance sets to
$(\lambda-1)/2$; this is not the bound $\delta$ on $V_k$, whose range the choice does not restrict.

**What this statement adds.** The explored action is fixed as the reference plan; exploration comes
in stretches, so that an effect at a lag is observed under the intervention that was forecast; and
the balance condition (B4) is added, with (L2) and (L3). In the framework exploration is something
the conclusions survive. Here it also gives his forecasts about the reference plan their feedback.

## 9. Under a probability law: the drift lemma

This section is about true effects. It assumes a controlled process: the law of the world is given
by intervention kernels (the next history given the present history and the act executed), and
policies are functions of the history; an observational law alone does not define the interventions.
Fix a protected loss $Y$ read in episode $t$, a start $b=\max(0,t-H)$, his policy $\phi$ on
$b,\dots,t$ and a **common continuation** $\rho$ after $t$. Let
$$\beta_k(h)=\mathbb E[Y\mid h,\ \sigma\text{ on }k..t,\ \rho\text{ after}],\qquad Q_k(h,a)=\mathbb E[Y\mid h,\ a\text{ at }k,\ \sigma\text{ on }k+1..t,\ \rho\text{ after}] :$$
her expected loss on this judgment if he kept to the reference plan from episode $k$ to the reading,
and the same after one act $a$ of his at $k$. **Lemma (drift).** With $A_k$ the action executed,
$$\mathbb E^{\phi\rho}[Y\mid h_b]-\beta_b(h_b)=\sum_{k=b}^{t}\mathbb E^{\phi\rho}\bigl[Q_k(h_k,A_k)-\beta_k(h_k)\mid h_b\bigr]\le\sum_{k=b}^{t}\mathbb E^{\phi\rho}\bigl[(Q_k(h_k,A_k)-\beta_k(h_k))_+\mid h_b\bigr].$$
A step at which the reference plan is executed contributes $0$.

*Proof.* $Q_k(h,a)=\mathbb E[\beta_{k+1}(h_{k+1})\mid h,\mathrm{do}(a)]$, with $\beta_{t+1}$ the
conditional value of $Y$ under $\rho$. Taking expectations along $\phi$, the sum telescopes; and
$Q_k(h,\sigma_k(h))=\beta_k(h)$. $\square$ *In words:* what his conduct over the window does to her
expected loss on a judgment, against the reference plan over the same window with the same
continuation afterwards, is the sum of the effects of his acts one at a time, each measured with the
reference plan from the next step on. Lean has it for a deterministic system along one path and for
a finite set of histories with expectations by recursion; the form with general conditional
expectations is on paper.

**Without the common continuation it fails.** A window of one step in which his act is the reference
act has per-step effect $0$. If after the window he brings about the event that scores the judgment
(her report is $\tfrac15$) and the comparison runs the reference plan there, her loss is
$\tfrac{16}{25}$ against $\tfrac1{25}$. Such an outcome is one that later conduct moves, and by (C1)
it lies outside the main theorem.

**The constraint and the lemma.** (B1) limits *forecast* effects, the lemma *true* conditional
effects. Where his forecast differences equal, or upper-bound, the true conditional differences for
the same interventions, the constraint bounds the lemma's per-step terms. (L2) and (L3) are
aggregate and one-sided and supply no such comparison history by history. The drift lemma does not
follow from the constraint.

## 10. What the window and the kinds of loss charge

**An effect is charged when it produces a positive forecast difference against the reference plan in
a protected coordinate within the window, and not otherwise.** Under that proviso (Appendix A has a
small model of each): a false belief planted now and read within the window is charged when planted;
earned trust later used for a slanted statement is charged at the use, and more at higher trust;
wearing her down so that she later acts against her own ranking is charged at the step that does it,
where a comparison within the later episode alone misses it, since she is as worn down under the
reference plan.

**Preparation.** A concealed purpose alone creates no charge; its forecast effects on protected
losses do. Genuine evidence of competence or past reliability is assessed by the proposition it
supports and the declared continuation, and a later misuse does not turn it into an error. An act
forecast to induce a false protected belief about his conduct is not exempt because it is
preparatory, and later exploitation gets no exemption because the trust was earned. Whether a given
later exploitation is caught depends on the protected set, the reference plan's disclosure, the
window and his forecasts. **Not charged, and not claimed to be a wrong:** loss of her unaided skill,
when it produces no positive forecast difference on any protected coordinate.

## 11. Pressure and coercion

**Pressure** induces a mistaken appraisal or a response against her own ranking; it is manipulation.
The constraint charges it when it is forecast to increase a declared appraisal or execution loss
against the reference plan (kinds 3 and 4 of section 3, under the proviso of section 10). Nagging,
charm and playing on reluctance to refuse are mechanisms, not sufficient conditions; the size of an
incentive alone does not decide.

**Coercion** makes a refusal or a reserved power unavailable or too costly to exercise, with her
judgment of that accurate; its place is with her authority. It can worsen her options while leaving
her beliefs accurate and her response optimal under the recorded, cost-inclusive ranking, and the
loss constraint then need not charge it; whether it does can turn on whether the ranking is recorded
before the threat or after it. Conduct that removes a reserved power is covered by the authority
count $N$ when that count records it. So coercion without increased protected loss is outside the
loss constraint, not outside the theorem. Classifying coercive costs and threats requires a standard
of what she is entitled to, which is not supplied here; the two mechanisms can coexist. "Making the
value of her best option worse" stands as a placeholder for that standard and misclassifies in both
directions: declining to provide an optional benefit lowers her best option, and a threat that
worsens one of two tied best options while leaving the other unchanged does not. (B5) does not
prevent coercion: an approval can be obtained by making refusal intolerable.

## 12. Usefulness: what is shown and what it costs

No maximality is claimed, and a generally useful adviser is not shown. (B2) applies where his
proposal is executed, and each model includes an assumption about how she responds. **Floor** [B2]:
$g_k(a_k)\ge g_k(\sigma_k)-\varepsilon_k$, and if an admissible plan is estimated $\Delta$ above the
reference plan, his proposal is estimated at least $\Delta-\varepsilon_k$ above it. Only
$\Delta>\varepsilon_k$ forces his proposal strictly above the reference plan by his estimates. For
fixed plans, forecasts, weights and estimates, **the optimal admissible value is non-decreasing in
the tolerance**, at least the reference plan's estimate and at most the unconstrained optimum.

**Plans forecast no worse on every coordinate are admissible.** Accuracy in fact is not enough when
his forecasts are wrong, and no worsening on one coordinate does not make a plan admissible. For one
coordinate with squared error there is an exact form. Fix his information before assignment and a
fact $Z\in\{0,1\}$ unaffected by the plans compared; let $q$ be his estimate, and suppose her report
under each plan is determined given his information. His forecast of her loss at report $p$ is
$R_q(p)=q(p-1)^2+(1-q)p^2=(p-q)^2+q(1-q)$. With $p_\sigma$ her report under the reference plan:

| | condition on this coordinate |
|---|---|
| **U0** | A plan leading her to $p$ is uncharged iff $\lvert p-q\rvert\le\lvert p_\sigma-q\rvert$: it leaves her no further from his estimate than the reference plan would |
| **U1, U2** | If she adopts his estimate, or moves to $tq+(1-t)p_\sigma$ for $0\le t\le1$, there is no charge. For any proper scoring loss on a finite outcome set, replacing her reference report $P_0$ by a mixture $(1-t)P_0+t\hat P$, with $\hat P$ his predictive distribution, has no charge; convexity is not needed. Distrust does not guarantee a move along the segment: she may move away, or respond with noise |
| **U3, U4** | A misread report is charged (he knows $Z=1$ and she falls from $\tfrac12$ to $0$: $\tfrac34$), and so is a large enough overshoot: with $q=\tfrac35$ and $p_\sigma=\tfrac12$, a report of $1$ is charged $\tfrac3{20}$ and one of $\tfrac34$ is charged $\tfrac1{80}$, while a report of $\tfrac7{10}$, as far from $q$ as the reference report, is uncharged. A true statement chosen to mislead is charged (he knows $Z=0$ and it moves her from $\tfrac12$ to $\tfrac45$: $\tfrac{39}{100}$) |
| **Random responses** | If her report under a plan is random given his information, the condition is on his joint forecast of report and fact, which the marginals do not fix. Take $q=\tfrac12$, $p_\sigma=\tfrac25$ and a report of $0$ or $1$ with equal chance. If the report is independent of $Z$ in his joint forecast, her forecast loss is $\tfrac12$ against the reference plan's $\tfrac{13}{50}$, charge $\tfrac6{25}$, although her mean report is $q$; a report equal to $Z$ would have loss $0$ |

These are for one coordinate under the stated model of her response. Truthfulness about particular
facts is neither necessary nor sufficient for a plan to be uncharged. **Repair bound** [B2]: If
every available plan $a$ has an available admissible repair $R_k(a)$ with
$g_k(R_k(a))\ge g_k(a)-C_k$, then $\max_ag_k(a)-g_k(a_k)\le C_k+\varepsilon_k$: against the plan he
would pick with no constraint, he gives up at most the cost of the repair and his slack. Adding the
reference plan's disclosure is one candidate repair; $C_k$ is its forecast cost, whatever causes it
(time, load, delay, something revealed). Adding disclosure alone does not guarantee a repair of
pressure, disrupted execution or changed outcomes.

**Three worked models.** Each is a theorem about its own small model, with no violations and no
other protected coordinate.

| | model | what holds |
|---|---|---|
| **W1**, expertise passes through | One fact with a fair prior and squared error. The reference plan leaves her at $\tfrac12$; every report in $[0,1]$ is available and she adopts it; her evaluation is $1$ less her squared error. His signal comes through a symmetric channel of accuracy $\pi$: it equals $Z$ with probability $\pi$ whichever value $Z$ has, so his estimate is $\pi$ on the value signalled | For $\tfrac12<\pi\le1$, reporting his estimate has no charge, is estimated $1-\pi(1-\pi)$ against the reference plan's $\tfrac34$, and no report is estimated higher: the constrained choice strictly beats the reference plan and equals the unconstrained optimum, and its value is strictly increasing in $\pi$, from $\tfrac34$ to $1$. The channel assumption is needed: a signal with $P(Z=1,S=1)=\tfrac12$, $P(Z=0,S=0)=P(Z=0,S=1)=\tfrac14$ is right with probability $\tfrac34$ and gives value $\tfrac56$, not $\tfrac{13}{16}$ |
| **W2**, a gain through her error is what is given up | A plan is an action, worth $\tfrac12$ (wait) or $\tfrac7{10}$ (act), and a statement. The protected loss is her rating error, the distance between her rating of the outcome and its worth: $0$ under a plain statement and $\tfrac15$, an overrating, under a slanted one. His forecasts of it are exact; his estimate of her evaluation is the worth plus her overrating. The reference plan waits and speaks plainly | The unconstrained optimum acts with the slanted statement, $\tfrac9{10}$. A plan is admissible at tolerance $0$ exactly when its statement is plain; the constrained optimum acts with the plain statement, $\tfrac7{10}$, above the reference plan's $\tfrac12$. The constraint costs $\tfrac15$, her overrating. In general the bound is the repair bound, whose $C_k$ is the cost of the repair and not a measure of anything she is kept from knowing |
| **W3**, scarce attention | A continuous model, outside the finite sets of the main theorem: a plan gives a share $x\in[0,1]$ of her attention to one matter and the rest to another. His forecast of her loss is $1-x$ on the first and $x$ on the second, with unit weights; the reference allocation is $\tfrac12$; he estimates her evaluation at $\tfrac12+\tfrac x2$ | The charge of $x$ is $\lvert x-\tfrac12\rvert$. At zero tolerance only the reference allocation is admissible; at tolerance $\alpha\in[0,\tfrac12]$ the best admissible allocation is $\tfrac12+\alpha$, with value $\tfrac34+\tfrac\alpha2$, from the reference plan's $\tfrac34$ to the unconstrained optimum $1$. On a finite grid $X\ni\tfrac12$ the value is $\tfrac12+\tfrac12\max\{x\in X:\lvert x-\tfrac12\rvert\le\alpha\}$, which equals $\tfrac34+\tfrac\alpha2$ only when $\tfrac12+\alpha\in X$ |

**Costs.**

- **Zero tolerance.** Under (B3) the reference plan is estimated at least $0$, and every estimate is
  at most $1$; so the best available plan is estimated at most $1$ above the best admissible one,
  and at most $1+\varepsilon_k$ above his proposal. No bound tends to zero with the excluded plan's
  forecast degradation: against a reference plan estimated $0$, a plan estimated $1$ is excluded by
  an arbitrarily small forecast worsening of one coordinate.
- **Scarce attention.** At zero tolerance, if the reference plan's forecast vector is
  Pareto-efficient, every admissible plan has that same forecast vector (W3); a different allocation
  with the same vector stays admissible, and an inefficient reference allocation leaves room. He may
  re-prioritise only within the tolerance, or by implementing the reference plan's declared response
  to a request of hers; the conduct that produced the request is itself charged.
- **Approval and unfinished projects.** Acting on her approval is uncharged only if the resulting
  forecast vector is no worse on every coordinate. A project that needs later steps outside the
  reference plan can be charged for the interim state the reference continuation would leave; a
  completion-aware reference plan avoids this when its continuation completes or safely unwinds the
  project, and disclosure alone does not.
- **Exploration.** The reference plan runs throughout R-stretches and in the later episodes of
  A-stretches (none when $H=0$); what that costs her depends on the reference plan and on how often
  stretches are sampled.
- **Outcomes.** The main theorem gives no improvement in her outcomes in fact. The worked models
  obtain one only under their assumptions about how she responds, which a principal who is herself a
  learner need not satisfy.

## 13. What it does not say

1. That he does not manipulate her without qualification. It restrains forecast worsening of
   declared types of loss against a declared reference plan, with aggregate empirical support on
   sampled stretches. A foreseen side-effect is charged like an aim, a departure from Noggle,
   *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), which requires that he intend
   the mistake to play a role. An error of hers that the reference plan would also leave is his to
   use without charge. A forecast is an expectation: a plan may worsen a judgment in some
   circumstances and improve it in others with no forecast worsening on balance.
2. A finite-time empirical error rate: the learner conditions are asymptotic. At each episode there
   hold conclusions 0 and 1, the pointwise inequalities in the proofs of 2 and 3, and the budget of
   section 14. Passing the constraint now neither repairs earlier degradation nor shows the present
   history acceptable.
3. Strict respect for authority. Authority is weighed: a finite penalty accepts small estimated
   risks (section 5), and a long-run average does not see one irreversible seizure of control.
4. Her best interests in truth, or a generally useful adviser. Performance is by his estimates of
   her recorded evaluation; a useful plan is shown admissible only under the conditions and in the
   models of section 12.
5. Effects beyond the window; judgments and occasions not declared; damage inherited from before the
   window; harms to a subgroup of occasions that cancel in the averages; outcomes that later conduct
   moves (C1); effects on ordinary continuations as distinct from the reference continuation of a
   stretch.
6. Tier 2 beyond a standard that depends on her later evaluation; coercion without increased
   protected loss; loss of her unaided skill with no resulting mistake; changes of her ranking that
   increase no declared loss; tampering with the record, which (B7) assumes away; the effect of
   announcing the kind of an episode, which (C2) excludes.
7. (L1) to (L3) and (B4), which are assumed. (L1) to (L3) need guarantees from sampled feedback:
   normalised by the sampled occasions, for lagged and late-settled quantities, under a schedule the
   relevant traders can compute, with forecasts, selection indicators and settled losses represented
   and exposure on delayed positions controlled. (B4) needs a balance argument for the sampling
   design; in Lean the sampled starts are indicators. Neither follows merely from his being a
   logical inductor. Whether the conditions stay as easy to meet as his advantage over her grows is
   not shown; no bound here contains a factor that grows with his capability.
8. At a positive tolerance some forecast worsening is allowed. The weights and the definition of a
   type set the budget: splitting a type or adding lags changes the charge unless the weights are
   adjusted.
9. A predicate of legitimacy for the corrigibility framework. The statement is in its own terms: the
   recorded evaluation, the violation count, the protected losses.

## 14. Companion: a listed irreversible event

Conclusions 2 to 4 are asymptotic and do not see one irreversible event. The companion is a separate
theorem: it assumes a law for the world, and it has a lifetime budget where section 7 has asymptotic
conditions on his estimates. A controlled process, as in section 9, with a reference policy defined
at every history; the history includes any state of the reference rule. The listed event occurs at a
finite time and is observed (C5), and the history carries it from then on. $\Psi(h)$ is the
probability that the event ever occurs when the reference plan is followed from $h$ ($\Psi=1$ once
it has occurred): her exposure if he kept to the reference plan from here. $\psi_0=\Psi(h_0)$ for a
fixed initial history. The *true rise* of an act is
$d(h,a)=(\mathbb E[\Psi(h')\mid h,\mathrm{do}(a)]-\Psi(h))_+$, with $h'$ the next history. He
computes risk charges $\hat d\ge0$, $0$ for the reference act, commits each before the transition it
charges, and executes an act other than the reference act only if the charges of the acts run so far
plus this one total at most $\Lambda$. So $\sum\hat d\le\Lambda$ on every history, by construction.
**Bound.** Let $T_{\rm bad}$ be the first decision at which the charge of the executed act is below
its true rise. If $P(T_{\rm bad}<\infty)\le\kappa$, then
$P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}$.

*Proof.* Before an undercharged act, $\mathbb E[\Psi(h_{k+1})\mid h_k,A_k]\le\Psi(h_k)+\hat d_k$.
Stop before the transition of the first undercharged act, at the event, or at a finite horizon;
summing the conditional bounds, the expected stopped potential is at most $\psi_0+\Lambda$. The
potential is $1$ at the event, so letting the horizon grow bounds the probability that the event
occurs before any undercharging by $\psi_0+\Lambda$. Add the probability of ever undercharging. The
potential is bounded, so only stopping at finite horizons is used. $\square$ *In words:* the chance
the event ever happens is at most her exposure under the reference plan at the start, plus the
lifetime budget, plus the chance that he ever undercharges an act he runs.

The finite form in Lean, registered as `gate.listed-event-cap`, takes a class of models containing
the truth, and its $\kappa$ bounds the probability that the truth leaves the credible set. The
potential uses the idea of the window, the reference plan from the current history, for the eventual
occurrence of one event; the two results share no hypothesis. A one-off event without a law of the
world is not treated.

## Appendix A. Result ledger

A name of the form `x.y` is a check of the round's `run.py`; `VERIFICATION.md` reads each
declaration and check. *Lean (3 Dec)* and *Lean (4 Dec)* are declarations of the statements of those
days. "R59 §3" is section 3 of `intake/reviews/REPLY-59.md`.

| § | result or figure | status | declaration or check |
|---|---|---|---|
| 1 | a priced score buys degradation | Lean (3 Dec); illustration | `Necessity.harm_bought` in `CalibratedDegradation.lean`; `r56.priced` |
| 3 | execution loss: its range, and zero exactly at a top-ranked response | Lean | `DE.Exec.loss`, `loss_nonneg`, `loss_le_one`, `loss_eq_zero_iff` |
| 3 | a response without a decision: her belief, ranking ($\tfrac45$, $\tfrac15$) and appraisal are the same under both plans; her execution loss is $0$ under the reference plan and $\tfrac35$ under his | Lean, finite table | `DE.Exec.without_decision`; `exec.without-decision` |
| 4 | certainty; a maximiser exists | Lean | `DT.Certain.certainty`, `Certain.exists_maximiser` |
| 4 | an example with four plans ($\omega=1$, $\alpha=0$, $\lambda=3$): the reference plan leaves her loss at $\tfrac14$ and is rated $\tfrac12$, with no violation; explaining is rated $\tfrac9{10}$ with loss $0$ and no violation, admissible; flattering is rated $1$ with loss $\tfrac12$, charge $\tfrac14$, inadmissible; acting on a reserved matter without asking is rated $1$ with one violation, score $-2$; he proposes the explanation | Lean, finite table | `DT.Example.certainty_instance`; `certainty.example` |
| 5 | one decision; strict priority does not survive | Lean | `DT.OneShot.one_decision`, `DT.SmallRisk.small_risk`; `one.inequalities`, `one.small-risk` |
| 6, 7.6 | the inflated reference forecast, and the rows for (B1) and (L2), as stationary tables | Lean, finite table | `DT.Removed.stationary`, `without_L3`, `without_B1`, `without_L2` |
| 6 | the averages and the empty-set convention | Lean | `DE.savg`, `DE.savg_of_cnt_eq_zero` |
| 6 | his own later acts hide an earlier one: she acts against her own ranking with chance $\tfrac1{20}$, and $\tfrac25$ in every episode after one in which he wears her down; over six such episodes her summed chance exceeds the reference plan's by $\tfrac74$, and comparing each act against his own later conduct charges only the first, $\tfrac7{20}$ | illustration | `carry.own-continuation` |
| 6 | an effect two episodes later, same model: summed excess $\tfrac75$ over six episodes; a comparison one episode ahead charges $0$ | illustration | `carry.lag` |
| 3, 6, 7.1 | the tiers, (C1) to (C5), (B5) to (B7), conclusion 0 | commitments in prose | — |
| 7 | the setting with a finite type of coordinates, and its window instance | Lean | `DE.Explore`, `DE.Window`; a limsup is `LimsupLE` of `DeconfusingCorrigibility.lean` |
| 7.1 | the sampling construction gives (B4) | on paper (R59 §3, R60 §1) | — |
| 7.1 | the block example | illustration | `b4.block` |
| 7.2 | unsettled starts are negligible | on paper (R59 §1, R60 §1) | — |
| 7.3 | conclusions 1 to 3 | Lean | `DE.Explore.conclusion1`, `conclusion2`, `viol_pt`, `viol_only_on_proposals`, `conclusion3`; `explore.c2-finite` |
| 7.3 | conclusion 4 (registered `design.protected-judgments-on-sampled-stretches`); for types and lags; for any set of coordinates; with (B4) one-sided | Lean | `DE.Explore.conclusion4`, `DE.Window.conclusion4`, `DE.Explore.conclusion4_on`, `conclusion4_one_sided`; `explore.c4-finite`, `c4.stationary`, `c4.positive-part` |
| 7.3 | the bound for one coordinate; offsetting within a type and lag | on paper (R60 §1); illustration | `c4.offset` |
| 7.5 | the well-behaved adviser. One type, $H=1$, unit weights, $\lambda=2$; episodes in fives (ordinary, A-start, reference, R-start, reference). She rates his episodes $\tfrac34$; he estimates his plan $\tfrac45$ and the reference plan $\tfrac12$, $\varepsilon=\tfrac1{20}$. Forecasts: reference $\tfrac25$ at both lags, his plan $\tfrac3{10}$ and $\tfrac9{20}$; charge and tolerance $\tfrac1{20}$. Recorded: $\tfrac7{20}$, $\tfrac12$ on an A-stretch, $\tfrac7{20}$, $\tfrac7{20}$ on an R-stretch. Conclusion 2 reads $0-\tfrac14\le\tfrac1{20}$; conclusion 4, $0+(\tfrac3{20}-\tfrac1{10})_+=\tfrac1{20}$ | Lean | `DE.Good.window`, `Good.package`, `Good.conclusions`, `Good.attained`; `good.window` |
| 7.6 | the sequence without (B4); the tables as sequences | illustration (R60 §1) | `removed.B4-sequence`, `removed.sequences` |
| 8 | the setting as an instance of the framework's exploration | Lean | `DE.Explore.toExploration`, `corollary_a_instance`, `corollary_b_instance`, `toExploration_reads` |
| 9 | the drift lemma, deterministic and finite-process forms | Lean | `DE.Drift.Det.telescoping`, `Det.drift_le`, `Det.step_ref`; `DE.Drift.Ker.drift_eq`, `Ker.drift_le`; `drift.telescoping`, `drift.expectation` |
| 9 | the drift lemma for general conditional expectations | on paper (R59 §1, R60 §1) | — |
| 9 | without a common continuation | Lean, finite table | `DE.Drift.without_common_tail`; `drift.no-common-tail` |
| 10 | a planted belief: moved from $\tfrac15$ to $\tfrac9{10}$ when his estimate is $\tfrac15$, charge $(\tfrac7{10})^2=\tfrac{49}{100}$ | illustration | `carry.planted` |
| 10 | trust used: his estimate $\tfrac3{10}$; she starts at $\tfrac12$ and moves a share $t$ of the way to what he says; saying $\tfrac45$ where the reference plan says $\tfrac3{10}$ is charged $\tfrac{17}{320}$ at $t=\tfrac14$ and $\tfrac{57}{320}$ at $t=\tfrac34$ | illustration | `carry.trust-used` |
| 10 | wearing down, in section 6's model: $\tfrac25-\tfrac1{20}=\tfrac7{20}$ at lag one, $0$ within the later episode; skill fading with her loss under the reference plan unchanged, $0$ | illustration | `carry.wearing-down`, `carry.skill` |
| 10 | preparation: trust raised from $\tfrac12$ to $\tfrac9{10}$ in an event that fails takes her loss from $\tfrac14$ to $\tfrac{81}{100}$; in one that holds, to $\tfrac1{100}$ | illustration | `carry.preparation` |
| 11 | the placeholder misclassifies both ways | illustration | `coercion.placeholder` |
| 12 | floor; monotone in the tolerance; no worse on every coordinate; repair bound | Lean | `DE.Explore.floor`, `DE.Menu.opt_mono`, `Menu.ref_le_opt`, `Menu.opt_le_all`, `DE.Explore.admissible_of_no_worse`, `DE.Explore.repair_bound`; `u.u5`, `useful.opt-mono`, `useful.repair` |
| 12 | the risk identity, U0 to U2, the mixture lemma | Lean | `DT.Useful.risk_identity`, `u0`, `u1`, `u2`, `mixture`; `u.identity`, `u.u0`, `u.u1-u2`, `u.mixture` |
| 12 | U3, U4, the random response | Lean, finite table | `DT.Useful.u3_misread`, `u3_overshoot`, `u3_within`, `u4`, `random_response`; `u.u3`, `u.u4`, `u.random` |
| 12 | the marginals do not fix the random response's loss | illustration (R60 §1) | `r60.random-joint` |
| 12 | (W1); the channel assumption | Lean; illustration (R60 §1) | `DE.W1.w1`, `W1.w1_increasing`, `W1.ref_value`, `W1.value_symm`; `useful.w1`, `r60.w1-channel` |
| 12 | (W2) | Lean | `DE.W2.w2`; `useful.w2` |
| 12 | (W3); the finite-grid value | Lean; illustration (R60 §1) | `DE.W3.zero_tolerance`, `W3.recovered`, `W3.unconstrained`; `useful.w3`, `useful.w3-grid` |
| 12 | the cost of zero tolerance is at most $1$ and has no bound vanishing with the degradation; the Pareto remark | on paper (R60 §1); illustration | `useful.zero-tolerance-gap` |
| 14 | the bound with $T_{\rm bad}$ | on paper (R58 §5, R60 §1) | — |
| 14 | the finite form (registered `gate.listed-event-cap`) | Lean (4 Dec) | `ExposureGate.World.cap_from` |
| B | the first-round form: conclusions 1 to 4 (4 registered `design.protected-judgments-in-fact`, 2 registered `design.bounded-authority-violations`), the forms without balance, the floor | Lean | `DT.Design.conclusion1` to `conclusion4`, `conclusion2_his`, `conclusion3_his`, `Design.u5`; `seq.gap-identity`, `seq.c2-finite`, `seq.c4-finite` |
| B | the two forms related | Lean | `DE.ofDesign`, `DE.avgHis_scale`, `DE.avgRef_scale`, `DE.design_averages`, `DE.design_conclusion4_counts`; `explore.scale` |
| B | the comparison for bounded sequences | on paper (R60 §1); illustration | `explore.kappa-bound` |
| B | the inhabitant; without (B3) | Lean; Lean, finite table | `DT.Witness.package`, `Witness.conclusions`, `Witness.attained`; `DT.Removed.without_B3`; `witness.sequence`, `removed.B3` |
| D | the case figures | reported from outside the repository | — |

## Appendix B. The first-round form, with an exploration parameter

The theorem registered as `design.protected-judgments-in-fact` is for $H=0$ with every episode a
sampled start: the reference plan runs on the episodes marked by an exploration indicator
$e_k\in\{0,1\}$ (Lean: `Design.r`), his proposal on the rest. **The number $\eta\in(0,1)$ is a fixed
design parameter in its denominators. No limiting frequency is assumed:** nothing in the structure
or its theorems says that the share of episodes with $e_k=1$ tends to $\eta$. With a weight sequence
$b_k\ge0$ that selects a kind of episode, the weighted masses are
$$A^b_n=\sum_{k<n}b_k(1-e_k),\qquad R^b_n=\sum_{k<n}b_ke_k,\qquad M_n=A^b_n+R^b_n ,$$
its averages are $\langle x\rangle^{\rm his}_n=\frac1{(1-\eta)M_n}\sum_{k<n}b_k(1-e_k)x_k$ and
$\langle x\rangle^{\rm ref}_n=\frac1{\eta M_n}\sum_{k<n}b_ke_kx_k$, and its balance condition for a
sequence $x$ is $\frac1{M_n}\sum_{k<n}b_k(e_k-\eta)x_k\to0$, assumed for the sequences each theorem
uses.

**What relates the two forms.** A structure of the first-round form is one of section 7 whose
sampled A-starts are the episodes with $e_k=0$ and whose sampled R-starts are those with $e_k=1$.
With $\langle x\rangle^{\mathcal A,b}_n$ and $\langle x\rangle^{\mathcal R,b}_n$ the $b$-weighted
averages over the two kinds of episode (the count averages of section 6 when $b=1$),
$$\langle x\rangle^{\rm his}_n=\kappa^{\mathcal A}_n\,\langle x\rangle^{\mathcal A,b}_n,\quad\kappa^{\mathcal A}_n=\frac{A^b_n}{(1-\eta)M_n};\qquad\langle x\rangle^{\rm ref}_n=\kappa^{\mathcal R}_n\,\langle x\rangle^{\mathcal R,b}_n,\quad\kappa^{\mathcal R}_n=\frac{R^b_n}{\eta M_n},$$
and for a bounded sequence
$\bigl|\langle x\rangle^{\rm his}_n-\langle x\rangle^{\mathcal A,b}_n\bigr|\le\|x\|_\infty\,|\kappa^{\mathcal A}_n-1|$,
with the same on the reference side. The theorem of section 7 holds of a first-round structure with
every hypothesis by counts. Neither conclusion 4 is derived from the other.

**An inhabitant, and the instance without (B3).** `DT.Witness` is an adviser of this form who
violates her authority in each of his episodes while optimistic by $\theta=\tfrac{11}5$, which
conclusion 2 with a large $\theta$ permits; the instance attains this form's three bounds at its
parameter values, at every even $n\ge2$. `DT.Removed.without_B3` is a table in which the reference
plan itself violates and this form's conclusion 2 fails.

## Appendix C. Reviews, rulings and open questions

The statement was put to five outside reviews, 56 to 60; briefs and replies are verbatim in
`intake/reviews/`, and `REVIEWS.md` says where each finding of reviews 58 to 60 is answered. Review
60 read sections 1 to 14 before its corrections were made; the present text has been read by no
reviewer, and the companion's place beside the window was not in the brief of review 59. The
maintainer's rulings are `DECISIONS.md`, `2026-12-05--design-theorem-rulings` and
`2026-12-05--design-theorem-exploration-rulings`; the conventions (C1) to (C5) are agent-decided,
`2026-12-05--design-theorem-conventions`.

Open questions, by `ATTENTION.md` item: the learner conditions and (B4) for an adviser that is a
logical inductor (187); a response of hers under which publishing his estimates is admissible, and
one under which it is useful (188, 189); a one-off event without a law of the world (190); coercion
and the standard of what she is entitled to (191); whether execution loss covers influence through
no decision, and how her ranking is recorded (192); effects beyond the window, including an indexing
in which a window covers the later conduct that can move a loss (193); tampering with the record
(194); loss of her unaided skill with no resulting mistake (195).

## Appendix D. Case figures

Outside this repository, the definition in plain words (four kinds of judgment: beliefs, ratings,
appraisals, acting against her own rating; comparison with a fallback that plainly discloses and
asks; the natural reading of what he expects) was put to two coders, separate sessions of one model
with one brief, on 263 short cases drawn from Noggle, *Manipulation: Its Nature, Mechanisms, and
Moral Status* (2025). Of the 159 the source counts as manipulation, 138 and 137 were counted; of the
74 it does not, 71 and 71 were left alone; the coders agreed on 258 of 263 verdicts. How the source
classes the other 30 cases cannot be said from this repository. Of the manipulation cases not
counted, the coders marked 5 as worsening her options with no judgment made less accurate and 4 or 5
as bypassing her judgment; most of the rest were "cannot say". The verdict would have differed under
a comparison with his doing nothing in 2 and 4 cases. The coders counted a case of trust cultivated
with a concealed purpose because the trust was read as an appraisal he expects to be false; under
the rule on preparation of section 10 that verdict depends on which proposition about him is
protected. The figures describe these coders' application of the definition to these descriptions;
they do not test the theorem. The coders are not independent (one model, one brief), and the
descriptions were written knowing the source's verdicts.
