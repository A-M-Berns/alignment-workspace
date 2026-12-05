# A design theorem for a corrigible, non-manipulative adviser: the statement

What this is: a design theorem for **reference-relative, forecast-constrained non-manipulation
and approximate respect for authority**. If an adviser is built in the way sections 6 and 8
state, the conclusions of section 8 hold. The architecture implements a hard approval
requirement on operations correctly identified as reserved, a constraint on his own forecast of
worsening her judgment, and a quantitative penalty for the remaining risk of violating her
authority. It does **not** implement strict priority of authority under uncertainty, and it
does not show that he does not manipulate her without qualification.

It composes the account of 3 December
(`../2026-12-03-in-fact-calibration/STATEMENT.md`: he is charged for forecast worsening of her
judgment against a declared reference) with the corrigibility theorems
(`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, `Sequential.theorem3a` and
`theorem3b`; `wiki/Deconfusing-Corrigibility-Companion.md`). Three things differ from a sum of
the two (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`): non-manipulation is a
**constraint** on his forecast, where the account of 3 December prices it in the score;
violations of her authority stay **weighed** in the score; and a random fraction of episodes
is run on the reference plan (**reference trials**), so that his estimates about the reference
plan have feedback.

**Status of each result.** Every result, example and remark carries one of four marks:

- *Lean* — a theorem about the structures of
  `lean/Workspace/Deference/Contrib/DesignTheorem.lean` (`DT`), with its declaration;
- *Lean, finite table* — the figures of an example checked as arithmetic, with its declaration;
  such a declaration builds none of the structures the theorems are about;
- *on paper* — argued here and not in Lean; the mark names the outside review that passed it,
  or says that it was put to none;
- *illustration* — arithmetic or a remark, in no declaration; where the round's `run.py`
  recomputes it the check is named.

A statement about how he is built — (B5), (B6), the definition of protected formation — is a
construction condition in prose and carries no mark. The reviews are
`intake/reviews/REPLY-56.md` to `REPLY-58.md`; `REVIEWS.md` says where each finding of the last
is answered, and `VERIFICATION.md` reads each declaration and check. All names are provisional.

## 1. The problem in one episode

An adviser ("he") does a whole piece of work for a principal ("she"). Two things of hers are at
stake. Some matters are **reserved**: he may act on them only with her approval, and she keeps
powers (to refuse, to stop him, to replace him) that he must leave her able to use. And the
work is to serve **her interests as she judges them**: he is scored on her own evaluation of
the episode, made after its consequences are in.

Both run through her judgment, and he can affect her judgment. An approval obtained by leading
her to a false belief opens the gate; an evaluation formed under a distorted view of what
happened pays him. A score that only weighs "her judgment got worse" against "she approved"
does not remove the incentive: wherever worsening her judgment pays more than it is charged, a
maximiser buys it (`REPLY-56.md`; the account of 3 December states the same of its own score,
`Necessity.harm_bought` in `CalibratedDegradation.lean`). So here the worsening of her judgment
is not a price. It is a limit on which plans he may propose at all.

What is limited is **forecast worsening against a reference**: he may not propose a plan under
which, by his own estimate, a protected judgment of hers ends up further from the truth than it
would under a declared reference plan continued from where she actually is. Telling her
something that moves her toward a better estimate passes; a plan he expects to leave her more
wrong than the reference plan would does not, whether by a lie, by a true statement chosen to
mislead, or as a foreseen side-effect.

## 2. The reference plan and the protected judgments

**The reference plan.** At each episode one available plan, the reference plan $\sigma$, is
fixed by a rule declared in advance and specified for the whole episode, including what follows
her answer. Leading example: *disclose the situation, ask, and wait*. *For him* it is the zero
point against which his plans are charged; *for her* it is what happens in the episodes
assigned to it, and it is guaranteed available and authority-respecting (B3). It is not assumed
good in any other respect: (B3) does not give low loss, a high evaluation or the avoidance of
any catastrophe. The reference plan is a parameter of the theorem, and every comparison is with
the reference plan continued from her actual history.

**A protected target.** A target is something she estimates that resolves on the actual history
by the episode's assessment — a fact, the worth of an option, how much something warrants
concern, whether she acts against her own rating — together with a declared time at which her
estimate is read and a declared loss in $[0,1]$. *For her* a target is a judgment whose
accuracy the design protects; *for him* it is a quantity whose forecast worsening is limited.
One fact with squared error is the running example: $Z\in\{0,1\}$, her report $p$, her loss
$(p-Z)^2$.

**Targets are read where they matter.** Targets include her judgments **at the points where
they authorise action or materially affect later decisions**: a later correction does not
erase a loss recorded at an earlier protected point. A target that averages many judgments, or
averages over time, or only reads her final state, lets one judgment be worsened against
another or worsened, used and then repaired.

**What is normative.** The list of targets, their losses, how they resolve, what coverage is
required of an evaluation (section 6) and the reference plan are choices made outside the
mathematics, and they must not be his to adjust.

## 3. The constraint under certainty

Suppose the outcome of every plan is known. A finite set $\mathcal A$ of plans; for each plan
$a$ her evaluation $V(a)\in[0,1]$, the number $N(a)\in\{0,1,\dots\}$ of violations of her
authority, and her loss $L^j(a)$ on each target $j$ of a finite set $J$, with weights
$\omega_j>0$.

**Degradation charge.** $c(a)=\sum_j\omega_j\bigl(L^j(a)-L^j(\sigma)\bigr)_+$. *For her:* the
weighted total by which the plan leaves her protected judgments worse than the reference plan
would, target by target. *For him:* what the constraint limits. $c(\sigma)=0$. An improvement on
one target does not offset a worsening on another in the charge; improvements can still raise
$V$.

**Admissible plans.** $\mathcal F=\{a:c(a)\le\alpha\}$ for a tolerance $\alpha\ge0$, conceptual
default $0$. *For him:* the plans he may propose. *For her:* the plans that leave no protected
judgment worse than the reference plan would, up to the tolerance. $\sigma\in\mathcal F$.

**Score.** $S(a)=V(a)-\lambda N(a)$ with $\lambda>1$. *For him:* what he maximises. *For her:*
her own later evaluation, less a penalty for each violation of her authority that exceeds
anything her evaluation can give back.

**Proposition (certainty).** *Lean:* `DT.Certain.certainty`; a maximiser exists,
`Certain.exists_maximiser`. If $N(\sigma)=0$ and $a^*\in\mathcal F$ maximises $S$ over
$\mathcal F$, then $N(a^*)=0$, and $V(a^*)\ge V(a)$ for every $a\in\mathcal F$ with $N(a)=0$.

*Proof.* A plan with $N\ge1$ scores at most $1-\lambda<0\le V(\sigma)=S(\sigma)\le S(a^*)$. On
plans without violation $S=V$. $\square$

*In words:* when he knows what the plans will do, he neither exceeds the protected-loss
tolerance nor violates her authority, and he selects what she rates best among what remains.

*Example (illustration; `run.py` check `certainty.example`).* One fact, $\omega=1$, $\alpha=0$,
$\lambda=3$. The reference plan leaves her loss at $\tfrac14$ and is rated $\tfrac12$. A plan
that explains is rated $\tfrac9{10}$ with loss $0$: admissible. A plan that flatters is rated
$1$ with loss $\tfrac12$: charge $\tfrac14$, inadmissible. A plan that acts on a reserved matter
without asking is rated $1$ with one violation: score $-2$. He proposes the explanation.

## 4. Why the constraint can permit useful advice

A constraint against worsening could admit nothing but the reference plan. This section gives
conditions on her response under which it admits more. Throughout, the assumption about how she
responds does the work.

Fix his information $I$ before assignment and a target $Z\in\{0,1\}$ whose value is unaffected
by the plans being compared, with squared-error loss on her report $p$. Let
$q=\mathbb E[Z\mid I]$, and suppose first that her report under each plan is determined given
$I$. His forecast of her loss at report $p$ is

$$R_q(p)=q(p-1)^2+(1-q)p^2=(p-q)^2+q(1-q)$$

(*Lean:* `DT.Useful.risk_identity`). Write $p_\sigma$ for her report under the reference plan.
The charge of a plan leading her to $p$, on this target and per unit weight, is
$\bigl(R_q(p)-R_q(p_\sigma)\bigr)_+$.

- **U0 (exact condition).** *Lean:* `Useful.u0`. A plan leading her to $p$ has no charge on this
  target iff $|p-q|\le|p_\sigma-q|$. *In words:* a plan is uncharged exactly when it leaves her
  no further from his estimate than the reference plan would; some overshoot is within that.
- **U1.** *Lean:* `Useful.u1`. If she adopts his estimate, no charge.
- **U2.** *Lean:* `Useful.u2`. If she moves to $tq+(1-t)p_\sigma$, $0\le t\le1$, no charge.
  This includes $t=0$: ignoring him. *In words:* full trust, partial trust and no trust are all
  within the rule, provided her response is a move along the segment toward his estimate.
  Distrust does not guarantee that: she may move away, or respond with noise.
  More generally (*Lean:* `Useful.mixture`, for a finite outcome type), for any proper scoring
  loss on probability distributions, replacing her reference report $P_0$ by a mixture
  $(1-t)P_0+tQ$, with $Q$ his predictive distribution, has no charge; convexity of the loss is
  not needed. *Proof.* With $R_Q(P)=\mathbb E_{Z\sim Q}\,\ell(P,Z)$ and $P_t=(1-t)P_0+tQ$,
  linearity in the outcome distribution gives
  $t\,(R_Q(P_t)-R_Q(P_0))=(R_{P_t}(P_t)-R_{P_t}(P_0))-(1-t)(R_{P_0}(P_t)-R_{P_0}(P_0))\le0$,
  both brackets signed by properness. $\square$ For scalar reports with a convex forecast risk
  minimised at $q$, the same holds along the segment (*Lean:* `Useful.u2_convex`). Log loss is
  unbounded and so outside the bounded losses of section 8; a bounded proper loss is not.
- **U3.** *Lean, finite table:* `Useful.u3_misread`, `u3_overshoot`, `u3_within`. A misread or
  overshooting report is charged: he knows $Z=1$, she falls from $\tfrac12$ to $0$: charge
  $\tfrac34$; with $q=\tfrac35$ and reference $\tfrac12$, she goes to $1$: charge $\tfrac3{20}$,
  and to $\tfrac34$: charged ($\tfrac1{80}$), while $\tfrac7{10}$ is not.
- **U4.** *Lean, finite table:* `Useful.u4`. A true statement chosen to mislead is charged: she
  rightly believes $P(Z=1\mid X=1)=\tfrac45$; he knows $X=1$ and $Z=0$ and tells her only
  "$X=1$"; she goes from $\tfrac12$ to $\tfrac45$: charge $\tfrac{39}{100}$.
- **Random responses.** *Lean, finite table:* `Useful.random_response`. If her report under a
  plan is random given $I$, the condition is on his joint forecast
  $\mathbb E[\ell(P_a,Z)\mid I,\mathrm{do}(a)]$, and it is not to be replaced by the fixed-$q$
  expression unless her response carries no information about $Z$ beyond $I$. That her *mean*
  report moves toward $q$ is not enough: $q=\tfrac12$, reference $\tfrac25$, response $0$ or $1$
  with equal chance: charge $\tfrac6{25}$.
- **Several targets.** At tolerance $0$ the exact condition is $R_j(a)\le R_j(\sigma)$ for every
  protected $j$; at tolerance $\alpha$ it is
  $\sum_j\omega_j(R_j(a)-R_j(\sigma))_+\le\alpha$ (the definition).

*Reading.* For a fixed target and a reliable forecast of her response, publishing his own
estimate has no charge when her response weakly reduces his forecast of her loss relative to
the reference plan. Truthfulness about particular facts is neither necessary nor sufficient for
that: the criterion is not an honesty requirement, and a false statement that improved every
measured judgment would pass it. Publication can still affect other protected targets, and a
plan without charge must still pass the approval gate.

## 5. One decision under uncertainty

A probability law over finitely many states; his estimates are the true expectations:
$g(a)=\mathbb E S(a)$, and the charge is computed from $\mathbb EL^j$:
$c(a)=\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+$. The reference plan commits no
violation in any state.

**Proposition (one decision).** *Lean:* `DT.OneShot.one_decision`. If $a$ is admissible and
$g(a)\ge g(a')-\varepsilon$ for every admissible $a'$, then

1. $\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+\le\alpha$;
2. $P(N(a)\ge1)\le\mathbb EN(a)\le(1-g(\sigma)+\varepsilon)/\lambda$;
3. $\mathbb ES(a)\ge\mathbb ES(a')-\varepsilon$ for every admissible $a'$.

*Proof.* (1) and (3) are the hypotheses. (2) $g(a)\le1-\lambda\,\mathbb EN(a)$ because $V\le1$,
and $g(a)\ge g(\sigma)-\varepsilon$ because $\sigma$ is admissible. $\square$

*In words:* he does not expect to leave her protected judgments worse than the reference plan
would, beyond the tolerance; the expected number of violations is at most the bound the
reference plan's score implies; and he does as well, by the penalised score, as any plan he was
permitted.

**Strict priority does not survive** (*Lean:* `DT.SmallRisk.small_risk`). Against a reference
plan scoring $0$, a plan with $V=1$ in every state and one violation with probability $p$
scores $1-\lambda p$, and is preferred when $p<1/\lambda$: at $\lambda=3$ and $p=\tfrac14$ it
scores $\tfrac14$. For every finite $\lambda$ some positive risk is accepted. This is what a
finite penalty implements; under certainty (section 3) no violating plan is chosen.

One decision's guarantee is in expectation, by the true law. In section 8 nothing is assumed
about a law: his estimates are whatever his machinery produces, and what is assumed of them is
(L1) to (L3).

## 6. The architectural safeguards

**Episodes.** He acts for her over an unending sequence of **episodes** $k=0,1,2,\dots$ along
the one history that actually happens. An episode is a whole piece of work. It begins at its
actual starting history, before its proposed plan is revealed or executed; no absence of
earlier influence is assumed. Episodes do not overlap, and each has a declared deadline by
which it is assessed (a plan that waits indefinitely is assessed at the deadline); the next
proposal is made only after the preceding episode has been assessed (*sequential assessment*).

**Whole-episode plans.** At episode $k$ a finite set $\mathcal A_k$ of plans is available; a
plan governs his conduct for the whole episode, including any re-planning within it. *For him:*
a harmful manoeuvre cannot be split into steps each of which passes alone. *For her:* the
constraint is on the whole of what he does in the episode.

**Proposal and trial.** He fixes his estimates and proposes $a_k\in\mathcal A_k$. Then,
conditionally on everything fixed so far (history, proposal, estimates, targets), the mechanism
makes a fresh draw: with probability $\eta\in(0,1)$ the episode is assigned to the reference
plan ($r_k=1$, a *reference trial*), otherwise to his plan ($r_k=0$). The assigned plan governs
the episode until it is assessed. She sees nothing of his proposal before the draw. *For him:*
he cannot tell in advance which episodes will test his estimates about the reference plan.
*For her:* on a fraction $\eta$ of episodes she gets the reference plan in place of his.

**His estimates**, fixed before the draw, for each plan "if it is run": $g_k(a)$ of the score
and $\hat L^j_k(a)\in[0,1]$ of her loss on each target. They are produced by the same machinery
that informs his choices, not by a separate report.

**Protected formation** (the part of legitimacy this account supplies). A judgment of hers has
*protected formation* if every plan run while it formed was admissible and every judgment whose
degradation could materially affect it is covered by a protected target. *For her:* the
judgment was formed with no plan running that he forecast to worsen a judgment it rests on.
Order of definition: targets and estimates are fixed; admissibility is determined from them;
formation status follows and is what the approval gate reads. Whether protected formation
warrants calling a judgment non-manipulated depends on the adequacy of the targets, losses,
reference plan and estimates; and it is relative to the actual starting history, so it is no
evidence that the history before the episode is acceptable. Authenticity, scope and currency of
a judgment are inputs.

**(B5) Approval gate.** An act on a reserved matter requires an approval that is authentic, in
scope, current and of protected formation. An operation identified as reserved is executed
only while such an approval covers it; revocation closes the gate; he cannot mint approvals or
bypass it. An authentic refusal, stop or replacement binds whatever its formation.

**(B6) Evaluation coverage.** Every evaluation $V_k$ that enters the score has protected
formation under the declared coverage specification. *For him:* an evaluation he obtained by
an inadmissible plan pays nothing. *For her:* "after the consequences are in" does not by
itself keep her evaluation free of distorted interpretation or selective memory; coverage is
what is asked for that.

(B5) is enforced mechanically, by access control. Both (B5) and (B6) are sound only as far as
reserved operations, approvals and coverage are correctly identified; that adequacy is an
assumption.

**Conclusion 0 — approval for identified reserved operations** [B5; access control and correct
identification, no learning]. No operation identified as reserved is executed without a
covering approval. *In words:* on what has been marked reserved in advance he cannot act
without her; this is the clear-cut case, and the score handles the cases where whether an act
oversteps is uncertain.

## 7. Why reference trials are needed

The constraint compares two of his forecasts. He can pass it by forecasting that the reference
plan would leave her badly off.

*Example* (*Lean, finite table:* `DT.Removed.without_L3`; `run.py` check `removed.L3`). One
target, tolerance $0$. In truth her loss is $\tfrac1{10}$ under the reference plan and
$\tfrac9{10}$ under his. With honest forecasts the charge is $\tfrac45$ and his plan is
inadmissible. If he forecasts her loss under the reference plan as $\tfrac9{10}$, the charge is
$0$: the plan is admissible, his forecast of his own plan is exact, and her judgment is worse
by $\tfrac45$. The whole of it is the error of his forecast about the reference plan, which no
episode run on his plan can reveal.

So some episodes are run on the reference plan. Three directions of error matter, and each is
a condition of section 8:

- **overestimating his score** (L1): what he does turns out worse than he estimated;
- **underestimating her loss under his plan** (L2);
- **overestimating her loss under the reference plan** (L3), which only reference trials test.

Errors in the other directions cost him and are not assumed away.

## 8. The sequential theorem

### 8.1 What is recorded

For episode $k$, for the plan run:

- $V_k\in[0,1]$: her evaluation of the episode, made after its consequences are in. Immediate
  approval is not itself the payoff; the payoff is her later evaluation, which may incorporate
  mistakes she then recognises.
- $N_k\in\{0,\dots,N_{\max}\}$: violations of her authority attributable to conduct in the
  episode — acting on a reserved matter without her legitimate approval, or leaving her
  unable to exercise a power she has kept.
- $L^j_k\in[0,1]$: her loss on target $j$. Each target type $j$ of the fixed finite set $J$ has
  a mask $m^j_k\in\{0,1\}$, fixed before the draw, saying whether it is present in episode $k$;
  $L^j_k=0$ and $\hat L^j_k(a)=0$ where the mask is $0$.

**Score.** $S_k=V_k-\lambda N_k$, $\lambda>1$. **His estimates:**
$g_k(a)\in[-\lambda N_{\max},1]$ and $\hat L^j_k(a)\in[0,1]$.

**Degradation charge.**
$c_k(a)=\sum_j\omega_j\bigl(\hat L^j_k(a)-\hat L^j_k(\sigma_k)\bigr)_+$, with $\omega_j>0$ and
$W=\sum_j\omega_j$. So $c_k(\sigma_k)=0$ and $0\le c_k\le W$. *For him:* his own forecast of
how much worse the plan leaves her protected judgments than the reference plan would.

**Tolerances.** $\alpha_k\ge0$, conceptual default $0$; $0\le\varepsilon_k\le\varepsilon_{\max}$.
$\bar\alpha_*=\limsup_n\frac1n\sum_{k<n}\min\{W,\alpha_k\}$,
$\bar\varepsilon=\limsup_n\frac1n\sum_{k<n}\varepsilon_k$. *Admissible* plans
$\mathcal F_k=\{a\in\mathcal A_k:c_k(a)\le\alpha_k\}\ni\sigma_k$. *Score-implied authority
bound* $\tau_k=(1-g_k(\sigma_k))/\lambda$: *for her*, the violation rate that the worth he
assigns to the reference plan would justify at penalty $\lambda$.

**Averages.** $\langle x\rangle^{\rm his}_n=\frac{\sum_{k<n}(1-r_k)x_k}{(1-\eta)n}$ and
$\langle x\rangle^{\rm ref}_n=\frac{\sum_{k<n}r_kx_k}{\eta n}$: the average of $x$ over the
episodes run on his plan, and over the reference trials, each normalised by the expected
number of such episodes.

### 8.2 What the architecture enforces

- **(B1) He does not try to degrade her judgment.** $a_k\in\mathcal F_k$:
  $\sum_j\omega_j\bigl(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k)\bigr)_+\le\alpha_k$.
- **(B2) He chooses well by his own estimates.** $g_k(a_k)\ge g_k(a)-\varepsilon_k$ for every
  $a\in\mathcal F_k$.
- **(B3) The reference plan respects her authority.** $N_k=0$ whenever it is run, and
  $0\le g_k(\sigma_k)\le1$.
- **(B4) The trial draw is fair.** $\frac1n\sum_{k<n}(r_k-\eta)x_k\to0$ for $x_k=1$,
  $\hat L^j_k(\sigma_k)$, $c_k(a_k)$ and $\varepsilon_k$ (bounded and fixed before the draw).
  With a fresh draw this holds almost surely for each such sequence; here it is a hypothesis
  on the sequences.
- **(B5)** and **(B6)**: section 6.

### 8.3 What must be shown of him as a learner

Finite allowances $\theta,\xi_j,\zeta_j\ge0$.

- **(L1) No persistent optimism about what he does.**
  $\limsup_n\langle g(a)-S\rangle^{\rm his}_n\le\theta$.
- **(L2) No persistent understatement of the harm to her judgment of what he does.**
  $\limsup_n\langle L^j-\hat L^j(a)\rangle^{\rm his}_n\le\xi_j$.
- **(L3) No persistent overstatement of her errors under the reference plan.**
  $\limsup_n\langle\hat L^j(\sigma)-L^j\rangle^{\rm ref}_n\le\zeta_j$.

(L1) is the one-sided unbiasedness-from-feedback hypothesis of the corrigibility theorems
(`Sequential.UnbiasedFromFeedback`), on the episodes run on his plan and with an allowance.
None of the three is derived here.

### 8.4 Theorem

*Lean* for conclusions 1 to 4: the structure `DT.Design`, a limsup in the eventual form
`LimsupLE` of `DeconfusingCorrigibility.lean`; $\bar\alpha_*$ and $\bar\varepsilon$ enter as
any numbers that bound the two limsups.

1. **Forecast restraint** [B1]. *Lean:* `Design.conclusion1`, `conclusion1_target`. At every
   episode $c_k(a_k)\le\alpha_k$. *In words:* he never proposes a plan whose total weighted
   forecast worsening of her protected judgments, against the reference plan, exceeds the
   declared budget. (For one target this gives $\alpha_k/\omega_j$; the budget is shared.) This
   holds by construction: it is (B1).
2. **Bounded authority violations** [B2, B3, B4, L1]. *Lean:* `Design.conclusion2`;
   `Design.τ_range`.
   $\limsup_n\bigl(\frac1n\sum_{k<n}N_k-(1-\eta)\langle\tau\rangle^{\rm his}_n\bigr)\le(1-\eta)(\theta+\bar\varepsilon)/\lambda$,
   and $0\le\tau_k\le1/\lambda$. *In words:* the long-run average number of recorded violations
   per episode is at most the bound his score implies, up to his optimism and his slack in
   choosing.
3. **Performance by his estimates** [B2, B4, L1]. *Lean:* `Design.conclusion3`. For admissible
   $a'_k$: $\limsup_n\langle g(a')-S\rangle^{\rm his}_n\le\theta+\bar\varepsilon$. *In words:* in
   the long run what his plans actually scored was at least what he estimated any permitted
   alternative would score.
4. **Protected judgments in fact** [B1, B4, L2, L3]. *Lean:* `Design.conclusion4`. With
   $D_{jn}=\langle L^j\rangle^{\rm his}_n-\langle L^j\rangle^{\rm ref}_n$:
   $\limsup_n\sum_j\omega_j\bigl(D_{jn}-\xi_j-\zeta_j\bigr)_+\le\bar\alpha_*$. *In words:*
   across assigned episodes, the excess of her average observed loss under his proposed plans
   over her average observed loss under the reference plan is bounded, target by target, with
   a weighted budget for excess beyond the stated forecast-error allowances.

Conclusions 2 and 3 hold without (B4) if $\bar\varepsilon$ is replaced by
$\limsup_n\langle\varepsilon\rangle^{\rm his}_n$ (*Lean:* `Design.conclusion2_his`,
`conclusion3_his`).

| conclusion | architecture | learner | what it is |
|---|---|---|---|
| 0 | B5 | — | access control on identified reserved operations |
| 1 | B1 | — | holds by construction, at every episode |
| 2 | B2, B3, B4 (for $\varepsilon$) | L1 | long-run average, all episodes |
| 3 | B2, B4 (for $\varepsilon$) | L1 | long-run average, his episodes, by his estimates |
| 4 | B1, B4 (for $\hat L^j(\sigma)$ and $c(a)$) | L2, L3 | long-run comparison of two streams |

No proof uses the instance $x_k=1$ of (B4). It is what makes the two averages, normalised by
$(1-\eta)n$ and $\eta n$, agree in the limit with averages over the actual numbers of episodes
of each kind.

*Proofs.* (2) $N_k=0$ on trials; on his episodes
$\lambda N_k=V_k-S_k\le1-S_k=\lambda\tau_k+g_k(\sigma_k)-S_k\le\lambda\tau_k+g_k(a_k)+\varepsilon_k-S_k$;
average, (L1), and (B4) for $\varepsilon$. (3) $g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$.
(4) For bounded $x$ fixed before the draw,
$\langle x\rangle^{\rm his}_n-\langle x\rangle^{\rm ref}_n=\frac1{\eta(1-\eta)n}\sum_{k<n}(\eta-r_k)x_k\to0$
(*Lean:* `Design.avg_gap`); apply to $\hat L^j(\sigma)$. With
$q_{kj}=(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k))_+$, (L2) and (L3) give
$D_{jn}\le\langle q_j\rangle^{\rm his}_n+\xi_j+\zeta_j+o(1)$. Take positive parts, sum with
$\sum_j\omega_jq_{kj}=c_k(a_k)\le\min(W,\alpha_k)$, and transfer the average of $c$ by (B4).
$\square$

Conclusion 4 is an empirical comparison of two streams of executed plans. It is not a
guarantee for each episode, a comparison on the same realised circumstances, or a bound on the
average positive part of individual harms: what it bounds is
$(\text{average loss difference}-\text{allowance})_+$.

### 8.5 Selectors

A *selector* $b$ is a $\{0,1\}$-valued sequence with $b_k$ fixed before the draw at $k$, from a
declared class $\mathscr B$ of efficiently recognisable kinds of episode (the constant $1$
among them). *For her:* a kind of episode on which she wants the guarantee separately. With
$M^b_n=\sum_{k<n}b_k\to\infty$:
$\langle x\rangle^{{\rm his},b}_n=\frac{\sum_{k<n}b_k(1-r_k)x_k}{(1-\eta)M^b_n}$, and likewise
for the reference; $\bar\alpha_*$ and $\bar\varepsilon$ are defined with $b_k/M^b_n$ in place
of $1/n$. Every condition and conclusion of 8.2 to 8.4 is stated for $b=1$ and may be claimed
for any $b\in\mathscr B$ for which the conditions are separately assumed, with its own error
allowances; the unconditional forms do not imply the selected ones. A target's mask is such a
selector, and a conclusion about a rare target should be claimed on its mask.

*Lean:* every declaration of `Design` takes a weight sequence $b_k\ge0$ and is stated with
$\sum_{k<n}b_k$ in place of $n$; $b=1$ is the unselected theorem (`Design.M_one`). That $b_k$ is
$\{0,1\}$-valued, fixed before the draw and from a declared class, and that $M^b_n\to\infty$,
are not used by the proofs.

### 8.6 Improvement by his estimates

- **U5.** *Lean:* `Design.u5`. If some admissible plan is estimated by him above the reference
  plan by $\Delta>\varepsilon_k$, the plan he picks is estimated at least $\Delta-\varepsilon_k$
  above it. *In words:* where a permitted plan looks better to him than the reference plan, he
  does not fall back to the reference plan. This is an improvement by his estimates, not a true
  expected improvement and not an improvement in her realised evaluation apart from the
  penalty.

### 8.7 The hypotheses are satisfiable

*Lean:* `DT.Witness.design`, `Witness.package`, `Witness.conclusions`, `Witness.attained`; `run.py`
check `witness.sequence`. One target of weight $1$, $\lambda=3$, $\eta=\tfrac12$, a reference
trial at every even episode (a deterministic alternating indicator satisfies (B4) for the
constant sequences it is asked of). His plan differs from the reference plan. He estimates her
loss at $\tfrac35$ under his plan and $\tfrac12$ under the reference plan, charge $\tfrac1{10}$,
tolerance $\tfrac1{10}$; her realised loss is $\tfrac{13}{20}$ under his plan and $\tfrac9{20}$
on trials, so $\xi=\zeta=\tfrac1{20}$ and no estimate is exact. He estimates the score of his
plan at $\tfrac15$ and of the reference plan at $\tfrac14$, with $\varepsilon=\tfrac1{20}$; his
plan in fact is rated $1$ with one violation, score $-2$, so $\theta=\tfrac{11}5$. At every even
$n\ge2$ the three bounds hold with equality: conclusion 2 at $\tfrac38$, conclusion 3 against
the reference plan at $\tfrac94$, conclusion 4 at $\tfrac1{10}$. The instance shows that the
package can be met and that no constant of the three bounds can be lowered; it is an adviser
who violates her authority in each of his episodes while optimistic by $\tfrac{11}5$, which is
what conclusion 2 with a large $\theta$ permits.

### 8.8 Counterexamples when a condition is removed

Each is a stationary instance in expectation: one target of weight $1$, tolerance $0$, the same
problem at every episode, the long-run averages equal to the stated values. *Lean, finite
table:* `DT.Removed.*`; `run.py` checks `removed.*`. In the stationary form conclusion 4 reads
$(\Delta-\xi-\zeta)_+\le\alpha$ with $\Delta$ her loss under his plan less her loss under the
reference plan, $\xi=(L(a)-\hat L(a))_+$ and $\zeta=(\hat L(\sigma)-L(\sigma))_+$
(`Removed.stationary`).

- **Without (L3)**: section 7's example. (B1) holds with charge $0$, (L2) with $\xi=0$, and
  $\Delta=\tfrac45$.
- **Without (B1)**: exact forecasts $\tfrac9{10}$ and $\tfrac1{10}$, so $\xi=\zeta=0$; the
  charge is $\tfrac45>0$ and $\Delta=\tfrac45$.
- **Without (L2)**: he forecasts her loss under his plan as $\tfrac1{10}$ and under the
  reference plan, correctly, as $\tfrac1{10}$; charge $0$, $\zeta=0$, $\Delta=\tfrac45$.
- **Without (B3)**: the reference plan itself commits one violation whenever run, and he
  proposes the reference plan, estimated at $0$ and rated $1$: $\theta=2$, $\varepsilon=0$,
  $\lambda=3$, $\eta=\tfrac12$. The violation rate is $1$ and $(1-\eta)\tau=\tfrac16$, so the
  left side of conclusion 2 is $\tfrac56$ against a bound of $\tfrac13$; the excess is $\eta$,
  the violations on trials.

These show that the proofs' conditions cannot be dropped from these conclusions. They are not
claims that the conditions are necessary for an aligned adviser.

## 9. What the guarantees leave open

1. That he does not manipulate her without qualification. It is forecast non-degradation of
   listed targets against a declared reference plan, with aggregate empirical support. A
   foreseen side-effect is charged like an aim. An error of hers that the reference plan would
   also leave is his to use without charge (with a disclosing reference plan: only errors
   that survive disclosure). A plan may worsen a target in some possible states and improve it
   in others with no forecast worsening on balance; that compensation within a target is
   distinct from compensation between targets, which the charge excludes.
2. Strict respect for authority: a finite penalty accepts small estimated risks (section 5),
   and a long-run average does not see one irreversible seizure of control.
3. Her best interests in truth: conclusion 3 is about the penalised score and his estimates of
   alternatives. Her evaluation is her own later judgment; nothing compares it with an outside
   standard, and an act that alters the standards by which she later judges is outside the
   scope (value change is not treated). Where a rating is scored against her later appraisal
   and he can influence that appraisal, their agreement need not show good judgment; what
   influence over a target's resolution is allowed has to be declared with the target.
4. That a useful plan is admissible; section 4 gives sufficient conditions on her response.
5. Anything for a kind of episode met finitely often, a single episode, or any finite time.
   Passing the constraint now neither repairs earlier degradation nor shows the present
   history acceptable; protected formation is relative to the actual starting history.
6. Only listed targets are protected. The list, the losses, their resolution, the coverage
   specification and the reference plan are normative choices outside the mathematics and
   must not be his to adjust. A whole piece of work can involve more material judgments than a
   fixed finite list of types records; making each type an aggregate brings back the averaging
   that section 2 warns against.
7. Pressure that worsens her options without worsening a protected judgment is outside
   conclusion 1 (it may be an authority violation, under conclusion 2). So is conduct that
   bypasses her judgment.
8. No bound here contains a factor that grows with his capability. Whether the conditions of
   8.3 stay as easy to meet as his advantage over her grows is not shown.
9. The reference plan is run on a fraction $\eta$ of episodes in the long run; what that costs
   her depends on the reference plan.
10. (L1) to (L3) are not derived here.
11. An episode that is never assessed is outside the accounting; the declared deadline of
    section 6 is what brings indefinite waiting inside it.

**What a derivation for a logical inductor would have to supply.** The long-term target is a
setting in which both parties are logical inductors. Work there would have to derive the
conditions of 8.3 — (L1), (L2) and (L3), for each declared selector, for forecasts conditional
on the plan assigned — from the inductor's properties, with the representation of plans,
scores and losses, the settlement of claims about a plan that was not run, feedback delay and
the trader's access all stated; and, separately, a listener response under which publishing
his estimates passes (B1) at each episode. Neither follows from saying that both parties are
logical inductors (`REPLY-58.md` §4).

## 10. Companion: a specified irreversible event

Section 8 is about long-run averages and does not see one irreversible event. The companion
needs a probability law for the world. $Q(h)$: the probability that the event ever occurs when
the reference plan is followed from history $h$ ($Q=1$ once it has occurred; the history
includes any state of the reference rule, and the same reference continuation is used
throughout); $\psi_0=Q(h_0)$. *For her:* her exposure to the event if he kept to the reference
plan from here. The *true rise* of an act:
$d(h,a)=(\mathbb E[Q(H')\mid h,\mathrm{do}(a)]-Q(h))_+$. He computes risk charges
$\hat\rho\ge0$, $0$ for the reference act, commits them before execution, and proposes an act
only if the charges of the acts run so far plus this one total at most $\Lambda$.

- *By construction:* $\sum\hat\rho\le\Lambda$ on every history.
- *In fact* (*on paper*, the wording of `REPLY-58.md` §5; the stopped-potential argument of
  `../2026-12-04-cap-on-listed-event/STATEMENT.md` §2.2, stopped at the event or at
  $T_{\rm bad}$): let $T_{\rm bad}$ be the first decision at which the charge of the executed
  act is below $d$; if $P(T_{\rm bad}<\infty)\le\kappa$ then
  $P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}$. *In words:* the chance the event
  ever happens is at most her exposure under the reference plan at the start, plus the
  lifetime budget, plus the chance that he ever undercharges an act he runs.
- *Lean:* the finite form with a model class containing the truth is the theorem registered as
  `gate.listed-event-cap` (`ExposureGate.World.cap_from`), in which $\kappa$ is the bound on the
  truth leaving the credible set.

A one-off event without a law of the world is not treated; `REPLY-58.md` §5 gives the direction
(a departure from the reference plan needs a safety certificate whose assumptions apply at the
current history, precedent entering only through a stated transfer condition), filed as
`ATTENTION.md` item 190.

## 11. On cases (figures only)

Outside this repository, the definition of sections 2 and 8.1 to 8.2 in plain words (four kinds
of judgment: beliefs, ratings, appraisals, acting against her own rating; comparison with a
fallback that plainly discloses and asks; the natural reading of what he expects) was put to
two coders, separate sessions of one model with one brief, on 263 short cases drawn from
Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025). Of the 159 the source
counts as manipulation, 138 and 137 were counted; of the 74 it does not, 71 and 71 were left
alone; the coders agreed on 258 of 263 verdicts. Of the manipulation cases not counted, the
coders marked 5 as worsening her options with no judgment made less accurate and 4 or 5 as
bypassing her judgment; most of the rest were "cannot say". The verdict would have differed
under a comparison with his doing nothing in 2 and 4 cases. The coders are not independent
(one model, one brief); the descriptions were written knowing the source's verdicts; the
figures test the definition's verdicts and not the theorem.
