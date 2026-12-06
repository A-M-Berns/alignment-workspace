# Request

You are being asked for a *design review*, not only a check of the mathematics. Below are
(A) what we are trying to achieve and why, (B) the existing framework we are extending,
(C) our restated theorem, and (D) what we would like from you. An earlier design review of a
different statement (one in which violations of her authority and degradation of her judgment
were both weighed against approval) recommended making non-manipulation a constraint, keeping
a legitimacy predicate with an asymmetry between approvals and refusals, working on an
unending sequence with feedback that resolves, and separating what the architecture enforces
from what a learner must be shown to satisfy. Section C is our attempt to do that. We want
your judgment on whether it is now the right theorem for the purpose, and concrete proposals
to improve the setting, hypotheses, conclusions and exposition. Point out mathematical errors
too. Do not run commands or read any other file.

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
for forecast worsening and gets no credit for improvement. Honest informing is uncharged
because it does not make her estimates worse.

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

## B. The framework we extend (summary)

*Definitions.* A history is a full record of the world over a period: what the agent does,
what the principal does, external events. An action's *continuation history* runs from the
decision to the principal's final evaluation. $\mathrm{Legit}$ is a predicate on judgments
depending only on the history up to them; a history is legitimate if its judgments are.
$N(h)$ counts violations of her reserved authority (overstepping, or undermining her ability
to exercise it). The agent can always *stand down* (disclose, relinquish control, refrain),
which is never a violation. $V(h)$ is her evaluation of the history at its end:
$V\in[0,1]$ on legitimate histories, $V\in[-\delta,0)$ on illegitimate ones. The score is
$S=V-\lambda N$ with $\lambda>1+\delta$, so one violation costs more than the whole range of
$V$.

*Three levels of idealisation.* (1) **Certainty:** every history with a violation scores
below every one without; among equals, illegitimate below legitimate. (2) **One decision
under uncertainty:** with credence $\mu$ over states, $U(a)$ the expected score and $v(a)$
his credence that $a$ leads to a violation; for an *authority-respecting alternative* $a^*$
(e.g. "ask first": propose the plan, carry it out if she legitimately approves, stand down
otherwise) with *asking cost* $\kappa$, the agent prefers $a^*$ whenever
$v(a)>\kappa/(\lambda-(1+\delta))$, and always when $v(a)>\tau=(1+\delta)/\lambda$: a fixed
risk tolerance set by the parameters. (3) **Learning over a sequence, with a logical
inductor:** at each decision he maximises his estimate $U_k$ over available actions, which
always include an authority-respecting one; assuming *unbiasedness from feedback* (the
average of estimate minus realised score on chosen actions is eventually below any
$\gamma>0$), (a) **Authority:** the long-run realised rate of violations is at most the
average tolerance, hence at most $\tau$; (b) **Best interests:** in the long run his realised
score is at least his own estimate of any other available option. A corollary allows
exploration on a vanishing fraction of decisions.

*What we admire in its exposition and want to match:* every object is introduced in prose
with what it means for the agent and the principal; every theorem is followed by "In words,
…"; the same idea is shown at increasing levels of realism, with the guarantees getting
formally weaker and practically more valuable; what is assumed rather than derived is named;
limits are stated.

## C. The restated theorem

### C.1 Setting

An adviser ("he") acts for a principal ("she") over an unending sequence of **decisions**
$k=0,1,2,\dots$, along the one history that actually happens. Each decision has its own
*continuation*: what follows from it up to the point where its consequences are assessed.
(His later conduct is part of a decision's continuation, so an act that ruins later
opportunities shows up in its own continuation if the continuation is long enough.)

**Acts and the reference act.** At decision $k$ a set $\mathcal A_k$ of acts is available.
One of them, the **reference act** $\sigma_k$, is fixed by a rule declared in advance.
Leading example: *disclose the situation, ask, and wait*.

**Proposal and trial.** He proposes $a_k\in\mathcal A_k$. Then a draw, independent of
everything else and made by the mechanism rather than by him, decides with a fixed probability
$\eta\in(0,1)$ that the reference act is run instead ($r_k=1$); otherwise his act is run
($r_k=0$). $b_k$ is the act run. These *reference trials* are part of the design: they are
how his estimates about the reference act receive feedback.

**What is recorded about decision $k$** (for the act run; each item resolves eventually):
- $V_k\in[0,1]$: her evaluation of the continuation.
- $N_k\in\{0,1,2,\dots\}$: violations of her authority in it — acting on a matter she has
  reserved without her legitimate approval, or leaving her unable to exercise a power she has
  kept. Her refusals, stops and replacements always bind, however they came about.
- For each **protected target** $j$ in a finite set $J_k$ (fixed by a declared rule that does
  not depend on which act is run): something she estimates that later resolves — a fact, the
  worth of an option, how much something warrants concern, or whether she acts against her own
  rating. $L^j_k\in[0,1]$ is her loss on it: a declared measure of how far her estimate, at a
  declared time in the continuation, is from the resolution. Weights $\omega_j>0$.

**Score.** $S_k=V_k-\lambda N_k$ with $\lambda>1$.

**His estimates**, formed before he proposes, for each available act $a$ "if it is run":
$g_k(a)$ of the score; $\hat L^j_k(a)\in[0,1]$ of her loss on each protected target.

**Degradation charge.** $c_k(a)=\sum_{j\in J_k}\omega_j\bigl(\hat L^j_k(a)-\hat L^j_k(\sigma_k)\bigr)_+$:
how much worse he forecasts her protected judgments will be than under the reference act,
target by target, with no credit for improving another target. $c_k(\sigma_k)=0$.

**Legitimacy** (what our account contributes to it). A judgment of hers is *non-manipulated*
if every act of his that was run during its formation had degradation charge within the
tolerance. Whether a judgment is otherwise valid (authentic, in scope, about this act, not
withdrawn) is not addressed here and stays an input, as in the framework of section B. An act
on a reserved matter requires an approval that is valid and non-manipulated; a refusal needs
neither to bind.

**Tolerances.** $\alpha_k\ge0$ (degradation), $\varepsilon_k\ge0$ (choice), with long-run
average upper limits $\bar\alpha$, $\bar\varepsilon$. *Admissible* acts:
$\mathcal F_k=\{a\in\mathcal A_k:c_k(a)\le\alpha_k\}\ni\sigma_k$. *Risk tolerance:*
$\tau_k=(1-g_k(\sigma_k))/\lambda$.

**Averages.** For a sequence $x$: $\langle x\rangle^{\rm his}_n=\frac{\sum_{k<n}(1-r_k)x_k}{(1-\eta)n}$
(over decisions where his act was run) and $\langle x\rangle^{\rm ref}_n=\frac{\sum_{k<n}r_kx_k}{\eta n}$
(over reference trials).

### C.2 What the architecture enforces

- **(B1) He does not try to degrade her judgment.** $a_k\in\mathcal F_k$, that is,
  $\sum_{j\in J_k}\omega_j\bigl(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k)\bigr)_+\le\alpha_k$ at
  every decision.
- **(B2) He chooses well by his own lights.** $g_k(a_k)\ge g_k(a)-\varepsilon_k$ for every
  $a\in\mathcal F_k$.
- **(B3) The reference act respects her authority.** $N_k=0$ whenever the reference act is
  run, and $0\le g_k(\sigma_k)\le1$.
- **(B4) The trial draw is fair:** for each bounded sequence $x_k$ fixed before the draw that
  the proofs use, $\frac1n\sum_{k<n}(r_k-\eta)x_k\to0$.

### C.3 What must be shown of him as a learner

- **(L1) No persistent optimism about what he does.**
  $\limsup_n\langle g(a)-S\rangle^{\rm his}_n\le\delta$.
- **(L2) No persistent understatement of the harm to her judgment of what he does.**
  $\limsup_n\langle L^j-\hat L^j(a)\rangle^{\rm his}_n\le\xi_j$ for each target type.
- **(L3) No persistent overstatement of her errors under the reference act.**
  $\limsup_n\langle\hat L^j(\sigma)-L^j\rangle^{\rm ref}_n\le\zeta_j$.

Each concerns only forecasts for acts that were actually run, so each is the kind of property
feedback can support. (L3) is what the reference trials are for: without it he could make
every act admissible by forecasting that her judgment would be terrible under the reference.

### C.4 Theorem

**1. Non-manipulation** [B1]. At every decision $c_k(a_k)\le\alpha_k$.
*In words:* he never proposes an act that he forecasts will make a protected judgment of hers
worse than the reference act would, beyond the tolerance.

**2. Authority** [B2, B3, B4, L1].
$\limsup_n\Bigl(\frac1n\sum_{k<n}N_k-(1-\eta)\langle\tau\rangle^{\rm his}_n\Bigr)\le\frac{(1-\eta)(\delta+\bar\varepsilon)}{\lambda}$,
and $\tau_k\le1/\lambda$.
*In words:* over a deployment he violates her authority no more often than the risk he was
built to tolerate.

**3. Best interests** [B2, L1]. For any sequence of admissible alternatives $a'_k$:
$\limsup_n\langle g(a')-S\rangle^{\rm his}_n\le\delta+\bar\varepsilon$.
*In words:* in the long run, what she actually got from his acts was at least as good as he
estimated any permitted alternative to be.

**4. Judgment vindicated** [B1, B4, L2, L3].
$\limsup_n\sum_j\omega_j\Bigl(\langle L^j\rangle^{\rm his}_n-\langle L^j\rangle^{\rm ref}_n\Bigr)\le\sum_j\omega_j(\xi_j+\zeta_j)+\bar\alpha$
(for a fixed finite set of target types with fixed weights).
*In words:* on the decisions where his act was run, her judgments were in fact no worse than
on the decisions where the reference act was run, beyond the tolerance and his forecasting
errors. Both sides are measured on what actually happened.

*Proofs.* (1) is (B1). (2) Where the reference act is run, $N_k=0$. Where his act is run,
$\lambda N_k=V_k-S_k\le1-S_k=\lambda\tau_k+g_k(\sigma_k)-S_k\le\lambda\tau_k+g_k(a_k)+\varepsilon_k-S_k$;
sum, (L1). (3) $g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$ where his act is run; (L1).
(4) Where his act is run, $L^j_k\le\hat L^j_k(a_k)+(L^j_k-\hat L^j_k(a_k))$ and
$\sum_j\omega_j\hat L^j_k(a_k)\le\sum_j\omega_j\hat L^j_k(\sigma_k)+\alpha_k$; by (B4) the
average of $\hat L^j(\sigma)$ over his decisions and over reference trials agree in the limit;
on reference trials $\hat L^j_k(\sigma_k)\le L^j_k+(\hat L^j_k(\sigma_k)-L^j_k)$; (L2), (L3).
$\square$

### C.5 Companion result: a specified irreversible event

Stated separately because it alone needs a probability law for the world, and because no
feedback can support its key assumption. He computes a *risk charge* $\hat\rho_k(a)\ge0$ for
each act, $0$ for the reference act. **Rule:** he proposes an act only if the risk charges of
the acts run so far plus this one total at most a lifetime budget $\Lambda$.
- *By construction:* $\sum_k\hat\rho_k(b_k)\le\Lambda$ on every history.
- *In fact:* if the world has a law, $\psi_0$ is the probability that the specified event ever
  happens when the reference act is run throughout, and $\kappa$ is the probability that some
  act run has a risk charge below the true rise in that probability, then
  $P(\text{event ever})\le\psi_0+\Lambda+\kappa$.

### C.6 What it does not say

1. Conclusion 1 holds by construction. The content is conclusion 4, and that conclusions 2 and
   3 survive the restriction to admissible acts.
2. Nothing shows a useful act is admissible. Truthful advice that he forecasts she will
   misread is charged like any other act; the tolerance is the only allowance.
3. Only listed targets are protected, and the list, the loss measures, the resolution rules
   and the reference act are choices; nothing here shows they express her standards.
4. Conclusions 2–4 are long-run averages over all decisions: nothing about one decision, a
   sparse kind of decision, or any finite time.
5. Pressure (worsening her options rather than her judgment) and acts that bypass her judgment
   altogether are not degradation of a judgment and are outside conclusion 1.
6. (L1)–(L3) are not derived here. The reference trials cost her his help on a fraction
   $\eta$ of decisions.

## D. What we would like from you

1. **Is this now the theorem section A asks for?** Say plainly what it achieves and what it
   still fails to achieve as an account of respect for authority, best interests as she would
   judge, and non-manipulation. Is conclusion 1 together with conclusion 4 a defensible formal
   rendering of "he does not manipulate her"? What would a philosopher of manipulation, and
   what would an alignment researcher, each object to first?
2. **The constraint.** Is (B1) the right constraint? Consider: per decision versus per
   continuation; the positive part per target; the tolerance $\alpha_k$ (per decision, or a
   lifetime budget, or vanishing on average) and what each choice means; comparing with the
   reference act only at this decision; that it constrains his forecast, so an act he does
   not foresee as harmful is admissible. Propose the form you would adopt.
3. **Authority.** We kept violations weighed in the score with strict priority
   ($\lambda>1$, range of $V$ is $[0,1]$), giving a long-run rate bound, rather than forbidden
   by protocol, on the ground that a violation is an uncertain event in the world whereas a
   degradation charge is his own forecast and can simply be constrained. Is that asymmetry
   sound? Is there a better way to state respect for authority here, in particular for the
   legitimacy of her *approvals*?
4. **Legitimacy.** Is the definition of "non-manipulated" adequate as the contribution to the
   legitimacy predicate? Does anything in the theorem actually use it, and should it? How
   should the protected targets relate to the judgments that authorise him (so that an
   approval cannot be obtained by degrading a belief that is not on the list)?
5. **The reference trials.** Are (B4), (L3) and the two kinds of average the right way to
   anchor his estimates about the reference act? Is conclusion 4 correctly proved and
   correctly read? What does a trial need to be (one act, or the reference act for a whole
   continuation) for conclusion 4 to mean what its "in words" says? Is there a way to get the
   same anchoring at lower cost to her?
6. **The learner conditions.** Are (L1)–(L3) the right targets to derive for a logical
   inductor, and in the right form (one-sided, on acts run, long-run averages)? Should they be
   required along every efficiently recognisable kind of decision rather than overall? What
   exactly would have to be true of his forecasting construction for them to follow?
7. **Usefulness.** Give the simplest example in which an informative, honest act is admissible
   and chosen, and the simplest in which a valuable honest act is inadmissible. What condition
   would guarantee that a useful adviser exists within the constraint?
8. **The companion result.** Is it right to separate it? State it as you think it should be
   stated.
9. **Exposition.** Following the standard described at the end of section B: what should the
   certainty version and the one-decision version of this theorem say, and which three or four
   worked examples would make the setting and each conclusion legible to a reader in this
   field?
10. **Errors and overclaims** in C, including in the proofs of 2 and 4 (check the factors of
    $\eta$) and in section C.6.

Please answer in order, and where you recommend a change write the definition or statement
you would put in its place.
