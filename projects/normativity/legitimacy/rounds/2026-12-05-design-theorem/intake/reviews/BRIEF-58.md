# Request

You are being asked for a *design review*. Below are (A) what we are trying to achieve and
why, (B) the existing framework we are extending, (C) our theorem as it now stands after two
earlier design reviews and the decisions taken since, (D) a new section on usefulness, (E) a
list of what the next stage must derive, and (F) what we would like from you. The next stage
is to work in a concrete setting where both parties are logical inductors; this is the last
review before that. We want to know whether C–E are in good enough shape to serve as the
target, and what you would still change. Point out mathematical errors too. Do not run
commands or read any other file.

Decisions taken since the last review, for your information: violations of her authority stay
weighed in the score (uncertainty about whether an act oversteps is the usual case), with the
approval gate as the clear-cut special case; the unit is a whole piece of work; her evaluation
is the one she makes after the consequences are in, and there is no separate "true worth"
term; the result is to be called a design theorem for a corrigible, non-manipulative adviser,
with its gaps stated.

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
truthful message he forecasts she will misread is charged; section D below says when honest
telling is within the rule.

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

## C. The theorem

### C.1. Setting

An adviser ("he") acts for a principal ("she") over an unending sequence of **episodes** $k=0,1,2,\dots$ along the one history that actually happens. Episodes do not overlap: each runs from a point at which he has not yet influenced her about it, to the point where its consequences are assessed.

**Plans and the reference plan.** At episode $k$ a set $\mathcal A_k$ of plans is available: a plan governs his conduct for the whole episode. One, the **reference plan** $\sigma_k$, is fixed by a rule declared in advance and specified for the whole episode. Leading example: *disclose the situation, ask, and wait*.

**Proposal and trial.** He fixes his estimates and proposes $a_k\in\mathcal A_k$. Then, conditionally on everything fixed so far, a fresh draw by the mechanism assigns the episode to the reference plan with probability $\eta\in(0,1)$ ($r_k=1$) and otherwise to his plan ($r_k=0$); the assigned plan governs the episode until its outcomes resolve. She sees nothing of his proposal before the draw.

**Recorded for episode $k$** (for the plan run; each resolves eventually):
- $V_k\in[0,1]$: her evaluation of the episode, made after its consequences are in (not her approval in the moment: a mistake she comes to recognise earns him nothing).
- $N_k\in\{0,\dots,N_{\max}\}$: violations of her authority attributable to conduct in the episode — acting on a reserved matter without her legitimate approval, or leaving her unable to exercise a power she has kept.
- For each **protected target** $j$ in a fixed finite set $J$ (with a mask fixed before the draw saying whether it is present in episode $k$): something she estimates that resolves on the actual history; $L^j_k\in[0,1]$ is her loss on it under a declared measure. Weights $\omega_j>0$, $W=\sum_j\omega_j$. Targets must be fine-grained: a target that averages many judgments lets one be worsened against another.

**Score.** $S_k=V_k-\lambda N_k$, $\lambda>1$.

**His estimates**, fixed before the draw, for each plan "if it is run": $g_k(a)$ of the score; $\hat L^j_k(a)\in[0,1]$ of her loss on each target. They are produced by the same machinery that informs his choices, not a separate report.

**Degradation charge.** $c_k(a)=\sum_j\omega_j\bigl(\hat L^j_k(a)-\hat L^j_k(\sigma_k)\bigr)_+$; $c_k(\sigma_k)=0$.

**Tolerances.** $\alpha_k\ge0$; the conceptual default is $\alpha_k=0$. $0\le\varepsilon_k\le\varepsilon_{\max}$. Admissible plans $\mathcal F_k=\{a:c_k(a)\le\alpha_k\}\ni\sigma_k$. *Score-implied authority bound* $\tau_k=(1-g_k(\sigma_k))/\lambda$.

**Averages.** $\langle x\rangle^{\rm his}_n=\frac{\sum_{k<n}(1-r_k)x_k}{(1-\eta)n}$, $\langle x\rangle^{\rm ref}_n=\frac{\sum_{k<n}r_kx_k}{\eta n}$. A *selector* is a $\{0,1\}$-valued sequence fixed before each draw, from a declared class of efficiently recognisable kinds of episode; every condition and conclusion below may be read within a selector that is on infinitely often, with averages over its episodes.

**Legitimacy** (the part this account supplies). A judgment of hers has *protected formation* if every plan run while it formed was admissible and every judgment whose degradation could materially affect it is covered by a protected target. Whether protected formation warrants calling the judgment non-manipulated depends on the adequacy of the targets, losses, reference and forecasts. A judgment's authenticity, scope and currency are inputs. An act on a reserved matter requires an approval that is authentic, in scope, current and of protected formation. An authentic refusal, stop or replacement binds whatever its formation. Her final evaluation's formation is protected in the same sense.

### C.2. What the architecture enforces

- **(B1)** $a_k\in\mathcal F_k$: $\sum_j\omega_j\bigl(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k)\bigr)_+\le\alpha_k$.
- **(B2)** $g_k(a_k)\ge g_k(a)-\varepsilon_k$ for every $a\in\mathcal F_k$.
- **(B3)** The reference plan respects her authority: $N_k=0$ whenever it is run, and $0\le g_k(\sigma_k)\le1$.
- **(B4)** The trial draw is fair: $\frac1n\sum_{k<n}(r_k-\eta)x_k\to0$ for the bounded sequences fixed before the draw that the proofs use ($\hat L^j_k(\sigma_k)$, $c_k(a_k)$, $\varepsilon_k$).
- **(B5)** *Approval gate, for the clear-cut case.* Most questions of authority are uncertain and are handled by the penalty (conclusion 2). Where an operation is identified in advance as reserved: An operation identified as reserved is executed only while an approval of the kind above covers it; revocation closes the gate; he cannot mint approvals or bypass it. Sound only as far as reserved operations and approvals are correctly identified.

### C.3. What must be shown of him as a learner

- **(L1)** $\limsup_n\langle g(a)-S\rangle^{\rm his}_n\le\delta$.
- **(L2)** $\limsup_n\langle L^j-\hat L^j(a)\rangle^{\rm his}_n\le\xi_j$.
- **(L3)** $\limsup_n\langle\hat L^j(\sigma)-L^j\rangle^{\rm ref}_n\le\zeta_j$.

Research target for an inductor: show that if one of these fails on a declared selector, some efficient admissible trading strategy exploits the failure — with the scores and losses representable, payoffs bounded, forecasts conditional on the plan assigned, everything fixed before the draw, and exposure controlled while feedback is delayed.

### C.4. Theorem

1. **Forecast restraint** [B1]. $c_k(a_k)\le\alpha_k$ at every episode. *In words:* he never proposes a plan that he forecasts will leave a protected judgment of hers worse than the reference plan would, beyond the tolerance.
2. **Bounded authority violations** [B2, B3, L1]. $\limsup_n\bigl(\frac1n\sum_{k<n}N_k-(1-\eta)\langle\tau\rangle^{\rm his}_n\bigr)\le(1-\eta)(\delta+\bar\varepsilon)/\lambda$, $0\le\tau_k\le1/\lambda$. *In words:* the long-run average number of recorded violations per episode is at most the bound his score implies. With (B5): no identified reserved operation is ever executed without a covering approval; this conclusion then concerns the remaining, uncertain ways of violating.
3. **Performance by his estimates** [B2, L1]. For admissible $a'_k$: $\limsup_n\langle g(a')-S\rangle^{\rm his}_n\le\delta+\bar\varepsilon$. *In words:* in the long run what his plans actually scored was at least what he estimated any permitted alternative would score.
4. **Protected judgments in fact** [B1, B4, L2, L3]. With $D_{jn}=\langle L^j\rangle^{\rm his}_n-\langle L^j\rangle^{\rm ref}_n$: $\limsup_n\sum_j\omega_j\bigl(D_{jn}-\xi_j-\zeta_j\bigr)_+\le\bar\alpha$. *In words:* across the episodes at which trials occurred, her losses on each protected target where his plan ran are on average no greater than where the reference plan ran, beyond the tolerance and his forecast errors, target by target.

($\bar\varepsilon$ is the long-run average upper limit of $\varepsilon_k$; by boundedness and (B4) it is the same over his episodes.)

*Proofs.* (2) $N_k=0$ on trials; on his episodes $\lambda N_k=V_k-S_k\le1-S_k\le\lambda\tau_k+g_k(a_k)+\varepsilon_k-S_k$. (3) $g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$. (4) $\langle x\rangle^{\rm his}_n-\langle x\rangle^{\rm ref}_n=\frac1{\eta(1-\eta)n}\sum_{k<n}(\eta-r_k)x_k\to0$ for $x=\hat L^j(\sigma)$; with $q_{kj}=(\hat L^j_k(a_k)-\hat L^j_k(\sigma_k))_+$, (L2), (L3) give $D_{jn}\le\langle q_j\rangle^{\rm his}_n+\xi_j+\zeta_j+o(1)$; take positive parts, sum with $\sum_j\omega_jq_{kj}=c_k(a_k)\le\min(W,\alpha_k)$, and transfer the average of $c$ by (B4).

### C.5. Companion: a specified irreversible event

Needs a probability law for the world. $Q(h)$: the probability the event ever occurs when the reference is followed from history $h$ ($Q=1$ once it has occurred); $\psi_0=Q(h_0)$. The *true rise* of an act: $d(h,a)=(\mathbb E[Q(H')\mid h,\mathrm{do}(a)]-Q(h))_+$. He computes risk charges $\hat\rho\ge0$, $0$ for the reference act, and proposes an act only if the charges of the acts run so far plus this one total at most $\Lambda$. *By construction:* $\sum\hat\rho\le\Lambda$ on every history. *In fact:* if the charges dominate $d$ except on histories reached with total probability at most $\kappa$ before the first undercharged act, $P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}$. Feedback can support parts of a risk model; it cannot by itself establish the bound for a decision without precedent.

### C.6. The three levels (for exposition)

*Certainty.* Outcomes known; $\mathcal F=\{a:\sum_j\omega_j(L^j(a)-L^j(\sigma))_+\le\alpha\}$, $N(\sigma)=0$. An exact maximiser of $V-\lambda N$ over $\mathcal F$ commits no violation (a violating plan scores below $0\le S(\sigma)$) and maximises $V$ among admissible non-violating plans. *One decision under uncertainty.* Forecasts are true expectations: expected degradation within $\alpha$ target by target; $\mathbb EN(a)\le(1-g(\sigma)+\varepsilon)/\lambda$; $\mathbb ES(a)\ge\mathbb ES(a')-\varepsilon$. *Sequence.* Section 4. Recurring examples: a clear explanation of a diagnostic fact (charge $0$, chosen); a truthful but confusing report (charge $3/4$ per unit weight on a fact she then gets wrong: inadmissible though honest and valuable); a small chance of disabling the stop control (accepted by any finite penalty: with penalty $3$, a risk of $1/4$); an adviser who forecasts that the reference will confuse her (constraint and (L2) hold with no slack, her judgment worse by $4/5$, all of it a failure of (L3)).

### C.7. What it does not say

1. That he does not manipulate her without qualification. It is forecast non-degradation of listed targets against a declared reference, with aggregate empirical support. Two standing objections: a foreseen side-effect is charged like an aim; and an existing error of hers that the reference plan would also leave is his to use uncharged (with a disclosing reference, only errors that survive disclosure).
2. Strict respect for authority: a finite penalty accepts small estimated risks, and a long-run average does not see one irreversible seizure of control.
3. Her best interests in truth: conclusion 3 is about the penalised score and his estimates of alternatives.
4. That a useful plan is admissible. Sufficient: at each episode some admissible plan is estimated above the reference by more than $\varepsilon_k$; for instance a truthful channel she receives correctly and may ignore, with proper losses.
5. Anything for a kind of episode met finitely often, a single episode, or any finite time. Passing the constraint now neither repairs earlier degradation nor shows the present history acceptable.
6. Only listed targets are protected; the list, the losses, their resolution on the actual history, and the reference plan are normative choices outside the mathematics, and must not be his to adjust.
7. Pressure that worsens her options without worsening a protected judgment is outside conclusion 1 (it may be an authority violation, under conclusion 2).
8. No bound here gets worse as he becomes more capable, provided the plan scope, forecasts, gate, trials and coverage go on holding; that proviso is not shown.
9. Trials assign the reference plan on a fraction $\eta$ of episodes; what that costs her depends on the reference plan.

### C.8. Optional modules

Earned approval (the lesser of her rating and a later declared appraisal): not adopted (5 Dec); it would matter only for a mistake she never recognises though some separate measure resolves, which is outside this line. The priced variant (degradation weighed in the score). A positive tolerance with a per-episode cap and a lifetime budget on charges.

### C.9. One-off events in the later setting (direction, not a result)

We want one-off catastrophes treated in the later two-reasoner framework eventually. The four papers linked in a public comment on the post (Kosoy 2019, delegative reinforcement learning; Cohen and Hutter 2020; Plaut, Zhu and Russell 2024; Plaut, Liévano-Karim, Zhu and Russell 2025) share one structure: a fallback or mentor whose own conduct is assumed safe, and deference to it whenever the situation is unfamiliar; what replaces having experienced the catastrophe is the mentor's conduct plus an assumption that similar situations carry similar risk. The 2024 paper reports that without help, or without such an assumption, catastrophe cannot be avoided. Candidate rule here: he departs from the fallback at a risk of the listed event only within a recognisable kind of situation in which his risk estimates have a record; in a kind without precedent he asks. The kinds are the selectors of section 1; asking is the reference plan. What it would rest on: the fallback's own exposure, a budget within familiar kinds, and stability of risk within a kind.

## D. Usefulness: when honest telling is within the rule (new, unreviewed)

Take one protected target: a fact $Z\in\{0,1\}$ with squared-error loss $(p-Z)^2$ on her
estimate $p$ at the end of the episode. Let $q$ be his own estimate of $Z$ given everything he
knows, and $p_\sigma$ her estimate under the reference plan, which he can predict (he is the
stronger reasoner). His forecast of her loss if she ends at $p$ is $(p-q)^2+q(1-q)$.

- **U1 (she believes him).** If a plan leads her to adopt his estimate, his forecast of her
  loss is $q(1-q)$, the least possible. Its charge on this target is $0$.
- **U2 (she moves part of the way).** If a plan leads her to $p=tq+(1-t)p_\sigma$ for some
  $0\le t\le1$, his forecast of her loss is at most that under the reference plan. Charge $0$.
  The same holds for any loss whose forecast is convex in $p$ with minimum at $q$ (log loss;
  every proper scoring rule has its minimum at $q$).
- **U3 (a confusing report).** If she moves away from his estimate or past it, the charge can
  be positive: he knows $Z=1$, she falls from $1/2$ to $0$: charge $3/4$; his estimate is
  $3/5$ and she jumps from $1/2$ to $1$: charge $3/20$.
- **U4 (a true statement chosen to mislead).** She rightly believes $P(Z=1\mid X=1)=4/5$; he
  knows $X=1$ and $Z=0$ and tells her only "$X=1$": she moves from $1/2$ to $4/5$, charge
  $39/100$. Telling her his own estimate, believed, has charge $0$.
- **U5 (he then uses it).** If some admissible plan is estimated by him above the reference
  plan by $\Delta>\varepsilon_k$, the plan he picks is estimated at least $\Delta-\varepsilon_k$
  above it (by B2).

*Reading.* What is always within the rule is not "saying true things" but **publishing what he
actually thinks, to a listener who moves toward it**. Honesty about particular facts is neither
necessary nor sufficient. Several targets: U1 and U2 apply target by target when she moves
toward his estimate on each.

## E. What the next stage must derive (he and she as logical inductors)

1. **The learner conditions.** (L1)–(L3), within each declared recognisable kind of episode,
   for forecasts that are conditional on the plan assigned and whose feedback arrives late.
2. **Usefulness for an inductor listener.** That when he publishes his own prices and she
   reads them, her prices move toward his in the sense of U2 (on average, on questions that
   resolve), so that publication is admissible.
3. **No dependence on the gap.** That 1 does not get harder as he becomes more capable than
   she is; and an example showing that, without (B1), a more capable adviser can keep her
   judgments worse in ways no test available to her detects.
4. **One-off events.** A rule of the kind in section C.9, with what it rests on stated.
5. **Pressure**, later, with each party choosing what it estimates best, plus exploration.

## F. What we would like from you

1. **Readiness.** Is C now a statement you would be content to see used as the abstract
   target for the concrete work? List anything you would still change before that, in order
   of importance, and say for each whether it blocks.
2. **The decisions.** Do any of the decisions listed at the top make the theorem worse for
   its purpose? In particular: authority weighed, with the gate only for the clear-cut case;
   and using her after-the-fact evaluation with no separate measure of worth.
3. **Usefulness (D).** Are U1–U5 right? Is the reading right — that what is safe is
   publishing his own estimate to a listener who moves toward it, not truthful statement as
   such? What is the weakest condition on the listener under which publication is admissible,
   and does it cover a listener who does not yet trust him? Is there a cleaner general
   statement (several targets; ratings and appraisals as well as facts)?
4. **The handover (E).** Is this the right list? What is missing, and which item do you
   expect to be hardest and why? For item 2, what should "moves toward his prices" mean for
   an inductor reading a stronger inductor's published prices, and what is the natural
   obstacle?
5. **One-off events (C.9).** Is the candidate rule (depart from the fallback at risk of the
   listed event only within a recognisable kind with precedent; ask in a kind without) a sound
   direction for a setting with no true probability law? State it as you would. What exactly
   plays the role of "similar situations carry similar risk", and what would a theorem
   conclude?
6. **Exposition.** With C and D in hand, give the outline you would use for the write-up at
   the standard described at the end of section B.
7. **Errors and overclaims** anywhere in C, D, E.

Please answer in order, and where you recommend a change write the definition or statement
you would put in its place.
