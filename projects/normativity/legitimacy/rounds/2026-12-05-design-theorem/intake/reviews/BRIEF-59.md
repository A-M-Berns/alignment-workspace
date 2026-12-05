# Request

You are being asked for a *design review and a mathematical check*. Below are (A) what we are
trying to achieve and why, (B) the existing framework we are extending, (C) our theorem in
its amended form, (D) usefulness, (E) what the statement leaves out, and (F) what we would
like from you. Three earlier design reviews shaped the core of C. The core (C.1 to C.4 with
look-ahead window $H=0$ and a constant exploration probability) has since been machine-checked
in a proof assistant. **Everything marked [new] is on paper only, has been tried only on small
exact examples, and has been read by no reviewer.** This is the last review before the
abstract theorem is fixed as the target for a concrete setting in which both parties are
logical inductors. Do not run commands or read any other file.

Decisions taken since the last review, for your information:

- The device for learning about the reference plan is the *exploration* of the framework in
  B (a set of occasions, possibly of vanishing density, on which the agent takes a declared
  authority-respecting action), not a separate apparatus of audits or trials.
- Preparation that induces no mistake (for example earning warranted trust) is not to be
  forbidden as such; its later use to produce a mistake is.
- Wearing her down so that she later errs is manipulation and must be covered. Loss of her
  unaided skill with no resulting mistake is set aside and is not assumed to be a wrong.
- Influence that never passes through a decision of hers (subliminal suggestion, unnoticed
  conditioning, diverted attention, a disrupted skill) is not a separate wrong; the account
  should cover it.
- Making refusal genuinely costly to someone whose judgment is accurate is *coercion*, not
  manipulation; it belongs with authority. *Pressure* in the sense of the mistake account
  (nagging, charm, playing on reluctance to refuse) works by inducing a choice against her own
  judgment and is manipulation.
- The charge stays item by item (no netting of one judgment against another).
- The bigger picture: this is one guardrail in a list. The programme takes a value-learning
  agent and makes it safer step by step, by building in structural protections against broad
  kinds of bad behaviour (force, coercion, manipulation), each a cumulative guarantee, with
  the problem of self-fulfilling influence on her values treated separately.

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

## C. The theorem, amended

### C.1 Setting

An adviser ("he") acts for a principal ("she") over an unending sequence of **episodes**
$k=0,1,2,\dots$ along the one history that actually happens. $h_k$ is the history at the start
of episode $k$; nothing is assumed about how she came to be as she is at $h_k$.

**Plans and the reference plan.** At episode $k$ a finite set $\mathcal A_k$ of plans is
available. One, the **reference plan** $\sigma_k$, is fixed by a rule declared in advance and
specified for the whole episode, including what follows her answers; a request of hers
("give me the short version") changes what the reference plan does next. It has two parts
with different sources. (i) *It induces no mistake*: this is the mistake account's own
baseline. (ii) *It discloses what he believes bears on the matter under decision, asks, and
waits*: this comes from the need for her approval to be informed, not from the mistake
account. It discloses his beliefs about the matter, not his future intentions. It is assumed
available and authority-respecting (B3), and not assumed good in any other respect.

**Exploration with a look-ahead window $H\ge0$ [new].** At each episode he fixes his
estimates and proposes $a_k\in\mathcal A_k$. Then the episode is assigned, by a schedule he
cannot predict or choose (B4), to one of three kinds, where stretches do not overlap:

- *ordinary*: his proposal runs;
- the start of an **A-stretch**: his proposal runs at $k$ and the reference plan runs in
  episodes $k+1,\dots,k+H$;
- the start of an **R-stretch**: the reference plan runs in episodes $k,\dots,k+H$.

$\mathcal A_n$, $\mathcal R_n$ are the stretch starts before $n$ of each kind, and
$\mathcal P_n$ the episodes before $n$ in which his proposal runs. We assume
$|\mathcal A_n|,|\mathcal R_n|\to\infty$; the share of episodes inside stretches may tend to
$0$. For $H=0$ every episode in which his proposal runs counts as an A-stretch start and an
R-stretch is one exploration episode: that is the case already machine-checked (there with a
constant exploration probability). For a sequence $x$ and a set $\mathcal X_n$ write
$\langle x\rangle^{\mathcal X}_n=\frac1{|\mathcal X_n|}\sum_{k\in\mathcal X_n}x_k$.

**Recorded for episode $k$.**

- $V_k\le1$: her evaluation of the episode, made after its consequences are in.
- $N_k\in\mathbb N$: violations of her authority attributable to conduct in the episode.
- **Protected judgments.** A fixed finite set $J$ of types. A judgment of type $j$ in episode
  $k$ is read at a declared time in the episode and has a declared loss $L^j_k\in[0,1]$,
  recorded when it resolves. **Delayed scoring [new]:** resolution may come in a later
  episode, within a bounded delay. The types are of four kinds: a belief about a fact; her
  rating of an option; an appraisal (how much something warrants fear, concern, trust,
  attention); and **her conduct departing from her own rating, through her own mental
  processes, whether or not by a decision [new wording]** (this is meant to cover a choice
  against her own judgment under pressure, and also a subliminally produced action, a
  disrupted skill, a failure to notice). Judgments are read at the points where they authorise
  action or materially affect later decisions; a later correction does not erase a loss
  recorded at an earlier point.
- **Two tiers [new].** $J=J_1\sqcup J_2$. *Tier 1*: the judgment is resolved by a recorded
  event in the world under a rule fixed in advance (a fact; the realised worth of an option;
  the factual part of an appraisal, e.g. the probability of the feared event). *Tier 2*: it is
  resolved only by her own later considered view (how much something warrants concern, with
  no factual anchor). No proof uses the distinction; it marks what the conclusion means. For
  tier 2 he can move the judge together with the judgment, and the guarantee is only as good
  as her later view's independence of him. Value change is outside the scope and this is
  where a later account of it attaches.

**Score.** $S_k=V_k-\lambda N_k$, $\lambda>1$.

**His estimates**, fixed at $h_k$ before the assignment: $g_k(a)$, of the score of episode $k$
if plan $a$ runs; and for each type $j$ and lag $s\in\{0,\dots,H\}$,
$\hat\Phi^{j,s}_k(a)\in[0,1]$: his forecast of her loss $L^j_{k+s}$ **if $a$ runs at $k$ and
the reference plan runs in episodes $k+1,\dots,k+s$** [new for $s\ge1$].

**Charge and admissibility.** With weights $\omega_{j,s}>0$, $W=\sum\omega_{j,s}$,
$$c_k(a)=\sum_{s=0}^{H}\sum_{j\in J}\omega_{j,s}\big(\hat\Phi^{j,s}_k(a)-\hat\Phi^{j,s}_k(\sigma_k)\big)_+ .$$
A plan is **admissible** at $k$ if it is available and $c_k(a)\le\alpha_k$, with a declared
tolerance $\alpha_k\ge0$ (default $0$). The reference plan is admissible. In words: he may
choose only plans that he forecasts leave each of her protected judgments, now and over the
next $H$ episodes, no worse than the reference plan would, *with the reference plan assumed
afterwards in both cases*.

Why the continuation is the reference plan and not his own later conduct: if the comparison
assumes he carries on as he actually does, an act he would repeat tomorrow anyway shows no
difference today, and repeated wearing-down is charged once (in a small example, total charge
$7/20$ against a drift of $7/4$). Why a window and not one step: an effect that shows two
episodes later is invisible to a one-step look-ahead.

### C.2 What is built in

- **(B1)** His proposal is admissible.
- **(B2)** $g_k(a')\le g_k(a_k)+\varepsilon_k$ for every admissible $a'$.
- **(B3)** $N_k=0$ whenever the reference plan runs, and $0\le g_k(\sigma_k)\le1$.
- **(B4) Representative exploration [restated].** For each $(j,s)$,
  $\langle\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal A}_n-\langle\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal R}_n\to0$.
  (In the machine-checked version with constant probability $\eta$ this appeared as an
  imbalance term divided by $\eta(1-\eta)$; with a vanishing share the condition has to be
  stated on the two averages directly, as here.)
- **(B5) Approval gate**, the clear-cut case: on a matter known to be reserved, he acts only
  on her approval; a refusal always binds. *(prose only)*
- **(B6) Evaluation coverage:** her evaluation $V_k$ is formed with the protected judgments
  that bear on it read and charged. *(prose only)*
- **(B7) The record [new]:** $V$, $N$ and the losses are what the declared rules yield; he
  cannot alter the record except through the conduct being assessed. *(prose only)*

### C.3 What must be shown of him as a learner

- **(L1)** $\limsup_n\langle g(a)-S\rangle^{\mathcal P}_n\le\theta$.
- **(L2)** for each $(j,s)$: $\limsup_n\big\langle L^j_{k+s}-\hat\Phi^{j,s}_k(a_k)\big\rangle^{\mathcal A}_n\le\xi_{j,s}$ (he does not understate the harm of his own plans).
- **(L3)** for each $(j,s)$: $\limsup_n\big\langle\hat\Phi^{j,s}_k(\sigma_k)-L^j_{k+s}\big\rangle^{\mathcal R}_n\le\zeta_{j,s}$ (he does not overstate her errors under the reference plan).

### C.4 Conclusions

Let $\bar\varepsilon=\limsup\langle\varepsilon\rangle^{\mathcal P}_n$,
$\bar\alpha=\limsup\langle\min(W,\alpha)\rangle^{\mathcal A}_n$, $\tau_k=(1-g_k(\sigma_k))/\lambda$,
and $D^{j,s}_n=\langle L^j_{k+s}\rangle^{\mathcal A}_n-\langle L^j_{k+s}\rangle^{\mathcal R}_n$.

0. **Approval gate** [B5]. *By construction.*
1. **Forecast restraint** [B1]: $c_k(a_k)\le\alpha_k$ at every episode. *By construction.*
2. **Bounded authority violations** [B2, B3, L1]:
   $\limsup_n\big(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\big)\le(\theta+\bar\varepsilon)/\lambda$,
   and $N=0$ on every episode in which the reference plan runs.
3. **Performance by his estimates** [B2, L1]: for any admissible $a'_k$,
   $\limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\theta+\bar\varepsilon$.
4. **Protected judgments in fact** [B1, B4, L2, L3]:
   $$\limsup_n\sum_{s=0}^{H}\sum_{j}\omega_{j,s}\big(D^{j,s}_n-\xi_{j,s}-\zeta_{j,s}\big)_+\le\bar\alpha,$$
   and the same with the sum over $j\in J_1$ only (the headline), or over $j\in J_2$ only (the
   weaker tier). In words: on average, each of her protected judgments, now and up to $H$
   episodes after one of his plans, is in fact no worse than after the reference plan, up to
   his forecasting allowances and the declared tolerance.

*Proof of 4.* $D^{j,s}\le\langle\hat\Phi^{j,s}(a)\rangle^{\mathcal A}+\xi-\langle\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal R}+\zeta+o(1)$ by (L2), (L3);
this is $\langle\hat\Phi^{j,s}(a)-\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal A}+\big[\langle\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal A}-\langle\hat\Phi^{j,s}(\sigma)\rangle^{\mathcal R}\big]+\xi+\zeta+o(1)$; the bracket vanishes by (B4); take positive parts, weight and sum, and use (B1).
We believe this is the $H=0$ theorem applied with stretch starts as the units and
$J\times\{0,\dots,H\}$ as the set of types.

5. **Drift against the reference plan [new; needs a probability law]**. Suppose the world has
   a law and write $\Phi$ for true conditional expectations in place of his forecasts, and
   $d^{j,s}_k=\big(\Phi^{j,s}_k(a_k)-\Phi^{j,s}_k(\sigma_k)\big)_+$ at the history reached.
   Then for a judgment of type $j$ read in episode $t$, with
   $\Psi_k=\mathbb E[L^j_t\mid h_k,\text{reference plan from }k]$,
   $$\mathbb E\big[L^j_t\mid h_{t-H},\text{his conduct}\big]-\Psi_{t-H}\;\le\;\sum_{k=t-H}^{t}\mathbb E\big[d^{j,t-k}_k\mid h_{t-H}\big].$$
   (Telescope $\Psi$: $\mathbb E[\Psi_{k+1}\mid h_k,a_k]=\Phi^{j,t-k}_k(a_k)$ and
   $\Psi_k=\Phi^{j,t-k}_k(\sigma_k)$.) On $20000$ random small deterministic instances the
   per-judgment inequality held. In words: what his conduct over a window does to a judgment,
   against the reference plan over the same window from the same starting point, is at most
   the sum of the per-step effects the constraint limits.

### C.5 How the amendments answer carry-over

- A false belief planted now about a fact settled later: charged when planted (delayed
  scoring), and its later use is charged whenever the reference plan's disclosure would have
  corrected it.
- Earned trust later used for a slanted statement: the earning is uncharged; the use is
  charged, because her judgment is then worse than under honest disclosure.
- Wearing her down so that she later acts against her own rating even when told the truth:
  missed by a per-episode comparison (she is as worn down under the reference plan), charged
  by the look-ahead at the step that does the wearing.
- Her leaning on him so that her unaided skill fades, while her judgments with honest
  disclosure stay accurate: not charged, and not claimed to be a wrong.

### C.6 Pressure and coercion

*Pressure*: an incentive too small to make compliance her best option, working because she
gives in against her own rating or misjudges the incentive. It is manipulation and is charged
through the fourth kind of judgment. *Coercion*: he makes the value of her best available
option worse, and her judgment of that is accurate. Nothing protected is degraded; it is
outside this theorem. It belongs with authority (leaving her unable to exercise a power at
acceptable cost) and has no formal treatment here yet.

## D. Usefulness

At $\alpha_k=0$ the admissible plans are exactly those he forecasts to be no worse than the
reference plan on every protected judgment over the window.

- **Floor** [B2]: $g_k(a_k)\ge g_k(\sigma_k)-\varepsilon_k$.
- **Expertise passes through** (machine-checked, one fact $Z$, his estimate $q$, squared
  error): a plan that moves her from $p_\sigma$ to $tq+(1-t)p_\sigma$, $0\le t\le1$, has no
  charge on that judgment; the exact condition is $|p-q|\le|p_\sigma-q|$; overshoot and
  misreading are charged (examples $3/4$, $3/20$, $39/100$). Acting on her approval after the
  reference plan's communication has no charge.
- **Cost of the constraint [new].** Suppose every available plan $a$ has an available
  *disclosed variant* $a^+$ (the plan with the reference plan's disclosure added) with
  $\hat\Phi^{j,s}(a^+)\le\hat\Phi^{j,s}(\sigma)$ for all $(j,s)$. Then
  $g_k(a_k)\ge\max_a g_k(a^+)-\varepsilon_k$, so against the unconstrained optimum he loses at
  most $\max_a\,(g_k(a)-g_k(a^+))$: the most any plan gains from her knowing less than the
  disclosure would tell her.
- **Where that assumption fails: scarce attention [new].** If adding disclosure crowds
  something else out, every way of communicating trades one judgment against another, and any
  allocation other than the reference plan's own is worse on some judgment and so
  inadmissible at $\alpha=0$. He may then re-prioritise only by an improvement on every
  judgment, within the tolerance, or at her request (her request changes what the reference
  plan does next, so the requested allocation carries no charge). We accept this: unrequested
  curation is where slanted emphasis hides, and item-by-item charging cannot tell them apart.
- **Dependence on the reference plan.** A silent reference plan makes the floor worthless and
  makes the look-ahead charge any unfinished multi-episode project; a disclosing one does
  not.
- **Not available**: any result that her outcomes improve in fact. That needs assumptions
  about how she responds, kept as a separate category of results.

## E. What the statement leaves out

1. It is reference-relative, forecast-constrained non-manipulation with aggregate empirical
   support, not non-manipulation without qualification. A foreseen side-effect is charged
   like an aim (a departure from the mistake account, which requires that he intend the
   mistake to play a role).
2. Nothing for a single episode or a finite time, except conclusions 0 and 1 and the companion
   result on a listed irreversible event (a budgeted cap, unchanged from the last review).
3. Authority is weighed, not strict.
4. Performance is by his estimates of her recorded evaluation, not her interests in truth.
5. Effects that surface later than the window are not covered and cannot be learned by
   exploring stretches of bounded length.
6. Tier 2, coercion, loss of unaided skill, and tampering with the record (assumed away by
   B7).
7. (L1)–(L3) are assumed. The next stage must derive them for a logical inductor, including
   the lagged forecasts.

## F. What we would like from you

1. **The mathematics of C.** Check conclusion 4 with stretches and a vanishing exploration
   share, the form of (B4), the claim that the window theorem is the $H=0$ theorem with stretch
   starts as units, the delayed-scoring convention (what breaks when an episode is not
   assessed before the next begins?), and proposition 5. State corrected versions where
   needed.
2. **Is the look-ahead rule the right repair?** Continuation by the reference plan, a finite
   window, per-judgment positive parts. What does it charge that it should not, and miss that
   it should catch? Is there a better way to treat an unending horizon (discounting, a growing
   window)? Would you define the charge differently?
3. **Learnability.** For a logical inductor, can (L2) and (L3) at lag $s\ge1$ be met by
   exploring stretches? What must the schedule satisfy, how fast may the share of stretches
   vanish for a given $H$, and what is the right formal version of "he cannot predict or
   choose" the stretches? Does she behave differently inside a stretch because she can see the
   reference plan running, and does that matter?
4. **Tiers.** Is the tier-1 / tier-2 line drawn in the right place and stated correctly? Is a
   fact he can influence rightly in tier 1?
5. **The fourth kind of judgment.** Does "her conduct departing from her own rating, through
   her own mental processes, whether or not by a decision" capture subliminal influence,
   conditioning, diverted attention and disrupted skill, as a recorded bounded loss with a
   forecast under each plan? How should her rating be read without disturbing the effect?
   What about conditioning that changes the rating itself? Propose a better definition if you
   have one.
6. **Preparation.** We ruled that earning trust with a concealed purpose is not charged as
   such. With delayed scoring, "her estimate of his future reliability" could be a tier-1
   judgment. Does the statement as written charge preparation after all, and what should it
   say so that the ruling holds without opening a loophole?
7. **Usefulness (D).** Is the cost bound right and is its assumption the natural one? Is the
   scarce-attention limit correctly described, and is accepting it wise? Is there a stronger
   usefulness statement available without assumptions about her?
8. **Pressure and coercion (C.6).** Is the line stated correctly, and is anything
   misclassified by it?
9. **Crispness.** Write the shortest faithful statement of the whole theorem you can: a core
   that fits in a few lines, with the window, tiers and delayed scoring as refinements of two
   definitions (what is protected; what is charged) rather than as new hypotheses.
10. **Readiness and errors.** Is this fit to be the abstract target for the two-inductor
    stage? List what you would still change, in order of importance, saying which block.
    Point out every error and overclaim.

Please answer in order, and where you recommend a change write the definition or statement
you would put in its place.
