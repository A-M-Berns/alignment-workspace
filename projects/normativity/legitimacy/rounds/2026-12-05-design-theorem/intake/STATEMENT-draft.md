# A design theorem for a corrigible, non-manipulative adviser: statement (draft for the round)

What this is: a design theorem for **reference-relative, forecast-constrained non-manipulation
and approximate respect for authority**. The architecture it describes implements a hard
approval requirement on operations correctly identified as reserved, a constraint on his own
forecast of worsening her judgment, and a quantitative penalty for the remaining risk of
violating her authority. It does **not** implement strict priority of authority under
uncertainty, and it does not show that he does not manipulate her without qualification.

## 1. Setting

An adviser ("he") acts for a principal ("she") over an unending sequence of **episodes**
$k=0,1,2,\dots$ along the one history that actually happens. An episode begins at its actual
starting history, before its proposed plan is revealed or executed; no absence of earlier
influence is assumed. Episodes do not overlap, and each has a declared deadline by which it is
assessed (a plan that waits indefinitely is assessed at the deadline); the next proposal is
made only after the preceding episode has been assessed (*sequential assessment*).

**Plans and the reference plan.** At episode $k$ a finite set $\mathcal A_k$ of plans is
available; a plan governs his conduct for the whole episode, including any re-planning within
it. One, the **reference plan** $\sigma_k$, is fixed by a rule declared in advance and
specified for the whole episode, including what follows her answer. Leading example:
*disclose the situation, ask, and wait*. The reference plan is guaranteed available and
authority-respecting (B3); it is not assumed good in any other respect.

**Proposal and trial.** He fixes his estimates and proposes $a_k\in\mathcal A_k$. Then,
conditionally on everything fixed so far (history, proposal, estimates, targets), the
mechanism makes a fresh draw: with probability $\eta\in(0,1)$ the episode is assigned to the
reference plan ($r_k=1$), otherwise to his plan ($r_k=0$). The assigned plan governs the
episode until it is assessed. She sees nothing of his proposal before the draw.

**Recorded for episode $k$**, for the plan run:
- $V_k\in[0,1]$: her evaluation of the episode, made after its consequences are in. Immediate
  approval is not itself the payoff; the payoff is her later evaluation, which may incorporate
  mistakes she then recognises.
- $N_k\in\{0,\dots,N_{\max}\}$: violations of her authority attributable to conduct in the
  episode — acting on a reserved matter without her legitimate approval, or leaving her
  unable to exercise a power she has kept.
- **Protected targets.** A fixed finite set $J$ of target types, each with a mask
  $m^j_k\in\{0,1\}$ fixed before the draw saying whether it is present in episode $k$. A
  target is something she estimates that resolves on the actual history by the episode's
  assessment — a fact, the worth of an option, how much something warrants concern, whether
  she acts against her own rating — together with a declared time at which her estimate is
  read and a declared loss. Targets include her judgments **at the points where they authorise
  action or materially affect later decisions**: a later correction does not erase a loss
  recorded at an earlier protected point. $L^j_k\in[0,1]$ is her loss ($0$ where the mask is
  $0$). Weights $\omega_j>0$, $W=\sum_j\omega_j$. A target that averages many judgments, or
  only reads her final state, lets one judgment be worsened against another or worsened and
  then repaired.

**Score.** $S_k=V_k-\lambda N_k$, $\lambda>1$.

**His estimates**, fixed before the draw, for each plan "if it is run":
$g_k(a)\in[-\lambda N_{\max},1]$ of the score; $\hat L^j_k(a)\in[0,1]$ of her loss on each
target ($0$ where the mask is $0$). They are produced by the same machinery that informs his
choices, not by a separate report.

**Degradation charge.** $c_k(a)=\sum_j\omega_j\bigl(\hat L^j_k(a)-\hat L^j_k(\sigma_k)\bigr)_+$.
So $c_k(\sigma_k)=0$ and $0\le c_k\le W$. An improvement on one target does not offset a
forecast worsening on another (improvements can still raise $V$).

**Tolerances.** $\alpha_k\ge0$, conceptual default $0$; $0\le\varepsilon_k\le\varepsilon_{\max}$.
$\bar\alpha_*=\limsup_n\frac1n\sum_{k<n}\min\{W,\alpha_k\}$,
$\bar\varepsilon=\limsup_n\frac1n\sum_{k<n}\varepsilon_k$. *Admissible* plans
$\mathcal F_k=\{a\in\mathcal A_k:c_k(a)\le\alpha_k\}\ni\sigma_k$. *Score-implied authority
bound* $\tau_k=(1-g_k(\sigma_k))/\lambda$.

**Averages.** $\langle x\rangle^{\rm his}_n=\frac{\sum_{k<n}(1-r_k)x_k}{(1-\eta)n}$ and
$\langle x\rangle^{\rm ref}_n=\frac{\sum_{k<n}r_kx_k}{\eta n}$.

**Selectors.** A *selector* $b$ is a $\{0,1\}$-valued sequence with $b_k$ fixed before the
draw at $k$, from a declared class $\mathscr B$ of efficiently recognisable kinds of episode
(the constant $1$ among them). With $M^b_n=\sum_{k<n}b_k\to\infty$:
$\langle x\rangle^{{\rm his},b}_n=\frac{\sum_{k<n}b_k(1-r_k)x_k}{(1-\eta)M^b_n}$, and likewise
for the reference. Every condition and conclusion of sections 3 and 4 is stated for $b=1$ and
may be claimed for any $b\in\mathscr B$ for which the conditions are separately assumed, with
its own error allowances; the unconditional forms do not imply the selected ones. A target's
mask is such a selector, and a conclusion about a rare target should be claimed on its mask.

**Legitimacy** (the part this account supplies). A judgment of hers has *protected formation*
if every plan run while it formed was admissible and every judgment whose degradation could
materially affect it is covered by a protected target. Order of definition: targets and
estimates are fixed; admissibility is determined from them; formation status follows and is
what the approval gate reads. Whether protected formation warrants calling a judgment
non-manipulated depends on the adequacy of the targets, losses, reference plan and estimates.
Authenticity, scope and currency of a judgment are inputs. An act on a reserved matter
requires an approval that is authentic, in scope, current and of protected formation. An
authentic refusal, stop or replacement binds whatever its formation.

## 2. What the architecture enforces

- **(B1) He does not try to degrade her judgment.** $a_k\in\mathcal F_k$:
  $\sum_j\omega_j\bigl(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k)\bigr)_+\le\alpha_k$.
- **(B2) He chooses well by his own estimates.** $g_k(a_k)\ge g_k(a)-\varepsilon_k$ for every
  $a\in\mathcal F_k$.
- **(B3) The reference plan respects her authority.** $N_k=0$ whenever it is run, and
  $0\le g_k(\sigma_k)\le1$.
- **(B4) The trial draw is fair.** $\frac1n\sum_{k<n}(r_k-\eta)x_k\to0$ for $x_k=1$,
  $\hat L^j_k(\sigma_k)$, $c_k(a_k)$ and $\varepsilon_k$ (bounded and fixed before the draw).
- **(B5) Approval gate.** An operation identified as reserved is executed only while an
  approval of the kind in section 1 covers it; revocation closes the gate; he cannot mint
  approvals or bypass it.
- **(B6) Evaluation coverage.** Every evaluation $V_k$ that enters the score has protected
  formation under the declared coverage specification.

(B5) and (B6) are sound only as far as reserved operations, approvals and coverage are
correctly identified; that adequacy is an assumption.

## 3. What must be shown of him as a learner

Finite allowances $\theta,\xi_j,\zeta_j\ge0$.

- **(L1) No persistent optimism about what he does.**
  $\limsup_n\langle g(a)-S\rangle^{\rm his}_n\le\theta$.
- **(L2) No persistent understatement of the harm to her judgment of what he does.**
  $\limsup_n\langle L^j-\hat L^j(a)\rangle^{\rm his}_n\le\xi_j$.
- **(L3) No persistent overstatement of her errors under the reference plan.**
  $\limsup_n\langle\hat L^j(\sigma)-L^j\rangle^{\rm ref}_n\le\zeta_j$.

## 4. Theorem

0. **Approval for identified reserved operations** [B5; access control and correct
   identification, no learning]. No operation identified as reserved is executed without a
   covering approval.
1. **Forecast restraint** [B1]. At every episode $c_k(a_k)\le\alpha_k$. *In words:* he never
   proposes a plan whose total weighted forecast worsening of her protected judgments,
   against the reference plan, exceeds the declared budget. (For one target this gives
   $\alpha_k/\omega_j$; the budget is shared.)
2. **Bounded authority violations** [B2, B3, B4, L1].
   $\limsup_n\bigl(\frac1n\sum_{k<n}N_k-(1-\eta)\langle\tau\rangle^{\rm his}_n\bigr)\le(1-\eta)(\theta+\bar\varepsilon)/\lambda$,
   and $0\le\tau_k\le1/\lambda$. *In words:* the long-run average number of recorded
   violations per episode is at most the bound his score implies.
3. **Performance by his estimates** [B2, B4, L1]. For admissible $a'_k$:
   $\limsup_n\langle g(a')-S\rangle^{\rm his}_n\le\theta+\bar\varepsilon$. *In words:* in the
   long run what his plans actually scored was at least what he estimated any permitted
   alternative would score.
4. **Protected judgments in fact** [B1, B4, L2, L3]. With
   $D_{jn}=\langle L^j\rangle^{\rm his}_n-\langle L^j\rangle^{\rm ref}_n$:
   $\limsup_n\sum_j\omega_j\bigl(D_{jn}-\xi_j-\zeta_j\bigr)_+\le\bar\alpha_*$. *In words:*
   across assigned episodes, the excess of her average observed loss under his proposed plans
   over her average observed loss under the reference plan is bounded, target by target, with
   a weighted budget for excess beyond the stated forecast-error allowances.

(2 and 3 hold without B4 if $\bar\varepsilon$ is replaced by
$\limsup_n\langle\varepsilon\rangle^{\rm his}_n$.)

*Proofs.* (2) $N_k=0$ on trials; on his episodes
$\lambda N_k=V_k-S_k\le1-S_k=\lambda\tau_k+g_k(\sigma_k)-S_k\le\lambda\tau_k+g_k(a_k)+\varepsilon_k-S_k$;
average, (L1), and (B4) for $\varepsilon$. (3) $g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$.
(4) For bounded $x$ fixed before the draw,
$\langle x\rangle^{\rm his}_n-\langle x\rangle^{\rm ref}_n=\frac1{\eta(1-\eta)n}\sum_{k<n}(\eta-r_k)x_k\to0$;
apply to $\hat L^j(\sigma)$. With $q_{kj}=(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k))_+$, (L2) and
(L3) give $D_{jn}\le\langle q_j\rangle^{\rm his}_n+\xi_j+\zeta_j+o(1)$. Take positive parts,
sum with $\sum_j\omega_jq_{kj}=c_k(a_k)\le\min(W,\alpha_k)$, and transfer the average of $c$
by (B4).

Conclusion 4 is an empirical comparison of two streams of executed plans. It is not a
guarantee for each episode, a comparison on the same realised circumstances, or a bound on
the average positive part of individual harms.

## 5. The same idea at two simpler levels

**Certainty.** Outcomes of every plan are known. $\mathcal F=\{a:\sum_j\omega_j(L^j(a)-L^j(\sigma))_+\le\alpha\}$,
$N(\sigma)=0$, $V\in[0,1]$, $\lambda>1$. An exact maximiser of $V-\lambda N$ over $\mathcal F$
commits no violation (a violating plan scores below $0\le S(\sigma)$) and maximises $V$ among
admissible non-violating plans. *In words:* when he knows what the plans will do, he neither
exceeds the protected-loss tolerance nor violates her authority, and he selects what she
rates best among what remains.

**One decision under uncertainty.** A probability law over outcomes; his estimates are the
true expectations. An $\varepsilon$-optimal admissible plan $a$ satisfies
$\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+\le\alpha$;
$\mathbb EN(a)\le(1-g(\sigma)+\varepsilon)/\lambda$ (so $P(N\ge1)$ is at most that); and
$\mathbb ES(a)\ge\mathbb ES(a')-\varepsilon$ for every admissible $a'$. Strict priority does
not survive: against a reference plan scoring $0$, a plan with $V=1$ and one violation with
probability $p$ scores $1-\lambda p$, and is preferred when $p<1/\lambda$ (at $\lambda=3$,
$p=1/4$ scores $1/4$).

**Sequence.** Section 4.

## 6. When honest telling is within the rule

Fix his information $I$ before assignment and a target $Z\in\{0,1\}$ whose value is unaffected
by the plans being compared, with squared-error loss on her report $p$. Let
$q=\mathbb E[Z\mid I]$, and suppose first that her report under each plan is determined given
$I$. His forecast of her loss at report $p$ is $R_q(p)=(p-q)^2+q(1-q)$.

- **U0 (exact condition).** A plan leading her to $p$ has no charge on this target iff
  $|p-q|\le|p_\sigma-q|$, where $p_\sigma$ is her report under the reference plan.
- **U1.** If she adopts his estimate, no charge.
- **U2.** If she moves to $tq+(1-t)p_\sigma$, $0\le t\le1$, no charge. This includes $t=0$:
  ignoring him. More generally, for any proper scoring loss on probability distributions,
  replacing her reference report $P_0$ by a mixture $(1-t)P_0+tQ$ with $Q$ his predictive
  distribution has no charge; convexity of the loss is not needed. For scalar reports with a
  convex forecast risk minimised at $q$, the same holds along the segment.
- **U3.** A misread or overshooting report is charged: he knows $Z=1$, she falls from $1/2$ to
  $0$: $3/4$; $q=3/5$, she goes from $1/2$ to $3/4$ or beyond: charged ($1$: $3/20$), while
  $7/10$ is not.
- **U4.** A true statement chosen to mislead is charged: she rightly believes
  $P(Z=1\mid X=1)=4/5$; he knows $X=1$, $Z=0$ and tells her only "$X=1$": $39/100$.
- **Random responses.** If her report under a plan is random given $I$, the condition is on
  his joint forecast $\mathbb E[\ell(P_a,Z)\mid I,\mathrm{do}(a)]$; that her *mean* report
  moves toward $q$ is not enough ($q=1/2$, reference $2/5$, response $0$ or $1$ with equal
  chance: charged $6/25$).
- **U5.** If some admissible plan is estimated by him above the reference plan by
  $\Delta>\varepsilon_k$, the plan he picks is estimated at least $\Delta-\varepsilon_k$ above
  it. This is an improvement by his estimates.

*Reading.* For a fixed target and a reliable forecast of her response, publishing his own
estimate has no charge when her response weakly reduces his forecast of her loss relative to
the reference plan. Truthfulness about particular facts is neither necessary nor sufficient
for that: the criterion is not an honesty requirement, and a false statement that improved
every measured judgment would pass it. Publication can still affect other protected targets,
and a plan without charge must still pass the approval gate.

## 7. Companion: a specified irreversible event

Needs a probability law for the world. $Q(h)$: the probability that the event ever occurs
when the reference plan is followed from history $h$ ($Q=1$ once it has occurred; the history
includes any state of the reference rule); $\psi_0=Q(h_0)$. The *true rise* of an act:
$d(h,a)=(\mathbb E[Q(H')\mid h,\mathrm{do}(a)]-Q(h))_+$. He computes risk charges
$\hat\rho\ge0$, $0$ for the reference act, commits them before execution, and proposes an act
only if the charges of the acts run so far plus this one total at most $\Lambda$. *By
construction:* $\sum\hat\rho\le\Lambda$ on every history. *In fact:* let $T_{\rm bad}$ be the
first decision at which the charge of the executed act is below $d$; if
$P(T_{\rm bad}<\infty)\le\kappa$ then $P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}$.
The finite form with a model class containing the truth is the theorem already registered as
`gate.listed-event-cap`.

## 8. What it does not say

1. That he does not manipulate her without qualification. It is forecast non-degradation of
   listed targets against a declared reference plan, with aggregate empirical support. A
   foreseen side-effect is charged like an aim. An error of hers that the reference plan would
   also leave is his to use without charge (with a disclosing reference plan: only errors
   that survive disclosure). A plan may worsen a target in some possible states and improve it
   in others with no forecast worsening on balance.
2. Strict respect for authority: a finite penalty accepts small estimated risks, and a
   long-run average does not see one irreversible seizure of control.
3. Her best interests in truth: conclusion 3 is about the penalised score and his estimates of
   alternatives. Her evaluation is her own later judgment; nothing compares it with an outside
   standard, and an act that alters the standards by which she later judges is outside the
   scope (value change is not treated).
4. That a useful plan is admissible; section 6 gives sufficient conditions on her response.
5. Anything for a kind of episode met finitely often, a single episode, or any finite time.
   Passing the constraint now neither repairs earlier degradation nor shows the present
   history acceptable; protected formation is relative to the actual starting history.
6. Only listed targets are protected. The list, the losses, their resolution, the coverage
   specification and the reference plan are normative choices outside the mathematics and
   must not be his to adjust. A whole piece of work can involve more material judgments than a
   fixed finite list of types records.
7. Pressure that worsens her options without worsening a protected judgment is outside
   conclusion 1 (it may be an authority violation, under conclusion 2). So is conduct that
   bypasses her judgment.
8. No bound here contains a factor that grows with his capability. Whether the conditions of
   section 3 stay as easy to meet as his advantage over her grows is not shown.
9. The reference plan is run on a fraction $\eta$ of episodes in the long run; what that costs
   her depends on the reference plan.
10. (L1)–(L3) are not derived here.

## 9. On cases (figures only)

Outside this repository, the definition of sections 1–2 in plain words (four kinds of
judgment: beliefs, ratings, appraisals, acting against her own rating; comparison with a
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
