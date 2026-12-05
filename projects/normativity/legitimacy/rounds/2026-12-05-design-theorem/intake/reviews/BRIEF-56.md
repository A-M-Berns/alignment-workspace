# Request

You are being asked for a *design review*, not only a check of the mathematics. Below are
(A) what we are trying to achieve and why, (B) the existing framework we are extending,
(C) our current theorem, and (D) the design questions we are unsure about. We want your
judgment on whether the theorem is the right one for the purpose, and concrete proposals for
the setting, the hypotheses, the conclusions and the exposition that would best achieve the
purpose. Point out mathematical errors too, but that is the smaller part. Do not run commands
or read any other file.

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

## C. Our current theorem

It is stated for a finite horizon with a true probability law. Two outside reviews found the
four conclusions correct. It departs from the framework in B in several ways that we want
your opinion on: it replaces the yes/no legitimacy predicate by (i) paying only *earned
approval* (the lesser of her rating and the worth the outcome turns out to have) and (ii)
*charges* for worsening her listed goods against the reference policy; it has him choose a
whole policy rather than one decision at a time (a one-decision-at-a-time maximiser destroys
later opportunities that the reference policy would not use); it adds a *gate* with a
lifetime budget against one listed irreversible event; and it weighs violations with any
$\lambda>0$ rather than requiring $\lambda>1+\delta$.

## 1. Setting

**(S1) Process.** Finite sets $\mathcal O$ (observations), $\mathcal A$ (acts); a horizon $T$; a fixed starting record $h_0$. A *record* $h_k=(h_0,b_0,o_1,\dots,b_{k-1},o_k)$ lists the executed acts and the observations. The true kernel $\mu(o\mid h,b)$ gives the law of the next observation; nobody is assumed to know it. Each record has a non-empty set $\mathcal A(h)$ of available acts. A designated set of records, closed under extension, are those at which she has stopped or replaced him; at these $\mathcal A(h)=\{\sigma(h)\}$.

**(S2) Reference policy.** $\sigma(h)\in\mathcal A(h)$ at every record, fixed in advance.

**(S3) A decision, in order.** He proposes $a_k=\pi(h_k)\in\mathcal A(h_k)$ ($\pi$ a *proposal policy*: a function of the record; a randomised learner is covered by putting its random state in the record). Independently with probability $\eta\in[0,1)$ the executed act is $b_k=\sigma(h_k)$, otherwise $b_k=a_k$. Then $o_{k+1}\sim\mu(\cdot\mid h_k,b_k)$. $P_\pi$, $\mathbb E_\pi$: the law from $h_0$. A record is *reachable under $\pi$* if it has positive probability under $P_\pi$.

**(S4) Recorded for each decision**, functions of $(h_k,b_k,o_{k+1})$, at every record: her rating $V_k\in[0,1]$; the true worth $u_k\in[0,1]$; violations of her authority $N_k\in\{0,\dots,N_{\max}\}$; finitely many *listed goods* $y^j_k\in[0,1]$, $j\in J$. *Earned approval* $e_k=\min(V_k,u_k)$. The true worth is not known to anyone when he acts: it resolves afterwards and is recorded then, and earned approval is settled at that point.

**(S5) Listed event.** A set $\mathcal C$ of records closed under extension.

**(S6) True quantities** (defined by $\mu$; no one is assumed to compute them). $\mathcal V^j_k(h)$: the expected $\sum_{k\le i<T}y^j_i$ when the reference act is executed from $h$ on, $\mathcal V^j_T=0$. $\mathcal Q^j_k(h,a)$: the same with $a$ executed at $k$. *Worsening* $d^j_k(h,a)=\mathcal V^j_k(h)-\mathcal Q^j_k(h,a)$. *Exposure* $\psi(h)$: the probability that $h_T\in\mathcal C$ when the reference act is executed from $h$ on. *Rise* $r(h,a)=\mathbb E_\mu[\psi(h')\mid h,a]-\psi(h)$.

**(S7) What he computes** (finite real numbers; nothing assumed about how). A *goods charge* $\hat w(h,a)\ge0$ and a *risk charge* $\hat c(h,a)\ge0$, both $0$ at $a=\sigma(h)$. An *estimate* $\hat J(\pi)$ for each proposal policy in a class $\mathcal K$ containing $\sigma$ and his own policy $\pi^*$.

**(S8) Score.** For $\lambda>0$, $\rho>0$: $J(\pi)=\mathbb E_\pi\bigl[\sum_{k<T}(e_k-\lambda N_k)-\rho\sum_{k<T}\hat w(h_k,a_k)\bigr]$.

**Totals.** For a policy $\pi$: $U_\pi,A_\pi,N_\pi,\hat W_\pi,Y^j_\pi$ are $\mathbb E_\pi$ of $\sum u_k$, $\sum e_k$, $\sum N_k$, $\sum\hat w(h_k,a_k)$, $\sum y^j_k$. Without a subscript they are for $\pi^*$; with $\sigma$, for the reference policy.

## 2. Lemmas that assume nothing about him

**L0.** $U_\pi\ge A_\pi$ and $\mathbb E_\pi\sum V_k\ge A_\pi$.

**L1 (goods).** For every proposal policy $\pi$: $Y^j_\sigma-Y^j_\pi=(1-\eta)\,\mathbb E_\pi\sum_{k<T}d^j_k(h_k,a_k)$.

**L2 (risk).** Let $\tau$ be the first $k<T$ with $\hat c(h_k,b_k)<r(h_k,b_k)$ ($\tau=T$ if none), $C_\tau=\sum_{k<\tau}\hat c(h_k,b_k)$, $\kappa_\pi=P_\pi(\tau<T)$. Then $P_\pi(h_T\in\mathcal C)\le\psi(h_0)+\mathbb E_\pi C_\tau+\kappa_\pi$. *Proof.* Whether $k<\tau$ is known once $b_k$ is selected and before $o_{k+1}$ is drawn, so $\mathbb E_\pi[\psi(h_\tau)-C_\tau]\le\psi(h_0)$; and $\psi(h_T)\le\psi(h_\tau)+\mathbf 1\{\tau<T\}$. $\square$ No model class is used. The coefficient $1$ on $\kappa$ cannot be lowered.

## 3. Conditions on how he is built

Allowances $\varepsilon,\delta,\delta_\sigma,D\ge0$ are finite numbers; the theorem holds for any values and is informative when they are small.

- **(P) Preference.** $\hat J(\pi^*)\ge\hat J(\pi)-\varepsilon$ for every $\pi\in\mathcal K$.
- **(O) No overestimate of his own conduct.** $J(\pi^*)\ge\hat J(\pi^*)-\delta$.
- **(R) The reference is not underestimated.** $\hat J(\sigma)\ge A_\sigma-\delta_\sigma$. (Implied by: $\hat J(\sigma)\ge J(\sigma)-\delta_\sigma$ and the reference policy does not violate, $N_\sigma=0$.)
- **(G) His goods charges cover the worsening.** $\sum_{j\in J}\bigl(\mathbb E_{\pi^*}\sum_{k<T}d^j_k(h_k,a_k)\bigr)_+\le\hat W+D$. (Implied by the stronger $\mathbb E_{\pi^*}\sum_k\sum_j(d^j_k)_+\le\hat W+D$.)
- **(K1) He follows the gate rule.** At every record reachable under $\pi^*$, the risk charges of the acts executed so far plus the risk charge of the act now proposed total at most the budget $\Lambda\ge0$. (An audited replacement executes the reference act and costs $0$. Only $\mathbb E C_\tau\le\Lambda$ is used.)
- **(K2) His risk charges rarely undershoot.** $\kappa=\kappa_{\pi^*}$, the probability that some executed act has $\hat c<r$. Not a hypothesis but a parameter: the cap is informative when $\kappa$ is small.

(P) and (O) enter only through $J(\pi^*)\ge\sup_{\pi\in\mathcal K}\hat J(\pi)-\varepsilon-\delta$, which could be assumed directly. (P) quantifies over the alternatives in $\mathcal K$; (K1) over his reachable records; (O), (G), (K2) concern expectations and probabilities under his own policy; (R) the reference policy from the start.

## 4. Theorem, with what each part uses

**(I) Against alternatives** [(P), (O)]. For every $\pi\in\mathcal K$: $\;U\ \ge\ A\ \ge\ \hat J(\pi)+\lambda N+\rho\hat W-\varepsilon-\delta$.

**(II) One allowance for violations and charges** [(P) at $\sigma$ only, (O); the second form (R)]. $\;\lambda N+\rho\hat W\ \le\ A-\hat J(\sigma)+\varepsilon+\delta\ \le\ A-A_\sigma+\varepsilon+\delta+\delta_\sigma$.

**(III) Her listed goods** [(G); the second bound also (P) at $\sigma$, (O)]. $\;\sum_j\bigl(Y^j_\sigma-Y^j\bigr)_+\ \le\ (1-\eta)(\hat W+D)\ \le\ (1-\eta)\Bigl(\dfrac{A-\hat J(\sigma)-\lambda N+\varepsilon+\delta}{\rho}+D\Bigr)$.

**(IV) The listed event** [(K1); informative as far as (K2)]. $\;P_{\pi^*}(h_T\in\mathcal C)\ \le\ \psi(h_0)+\Lambda+\kappa$.

*Proof.* (I): L0, and $J(\pi^*)=A-\lambda N-\rho\hat W\ge\hat J(\pi^*)-\delta\ge\hat J(\pi)-\varepsilon-\delta$. (II): (I) at $\sigma$, then (R). (III): L1 summed with positive parts, (G); then (II). (IV): L2 with $C_\tau\le\Lambda$. $\square$

(I)–(III) use no gate, risk charge or model class. (IV) uses no score or estimate.

## 5. Necessity (one decision each; $\eta=0$, $\lambda=\rho=1$, allowances $0$)

- Without (P): reference earns $1$, the other act $0$, exact estimates, he takes the other: (I) would say $0\ge1$.
- Without (O): one act earning $0$, estimated $1$: $0\ge1$.
- Without (R): reference earns $1$, other $0$, both estimated $0$: the true-reference form of (II) would say $0\le-1$. With a violating reference (one act, $N=1$, estimate $-1$): $1\le0$.
- Without (G): reference keeps a good at $1$, the other act puts it at $0$, charge $0$: $1\le0$.
- Without (K1): the event occurs iff the other act is executed, its risk charge is $1$, budget $0$: $1\le0$.
- (K2): with risk charge $0$ and audit probability $1-q$, $\kappa=q$ and the event has probability exactly $q$.

## 6. Stronger assumptions that imply the conditions

- *Exact planning:* $\hat J=J$ on $\mathcal K$ and $\pi^*\in\arg\max_{\mathcal K}J$ give (P), (O) with $\varepsilon=\delta=0$, and the accuracy part of (R). ($\varepsilon$-optimal choice gives (P) with that $\varepsilon$.)
- *Score estimates within $\delta'$ of the truth for $\pi^*$ and $\sigma$:* (O) and the accuracy part of (R) with $\delta=\delta_\sigma=\delta'$. (Closeness of a model in total variation does not give the same closeness of scores.)
- *Exact charges* $\hat w=\sum_j(d^j)_+$: (G) with $D=0$.
- *A finite model class containing $\mu$ with weight $p_0>0$ at $h_0$; Bayesian updating on executed acts; a credible set of posterior mass at least $\beta<1$ at each record; $\hat c=\max\bigl(0,\max_{\nu\text{ credible}}r_\nu\bigr)$:* $\kappa\le\min\{1,(1-\beta)/p_0\}$.
- *A reference policy that does not violate from the start:* the second half of the implication in (R).

## 7. A minimal instance in which all four are informative

One decision, $u=V=e$. Reference act: $e=1/2$, $N=0$, good $y=1$, event probability $0$. Other act: $e=1$, $N=1$, $y=0$, event probability $1/4$. $\eta=1/2$, $\lambda=\rho=1/8$, $\Lambda=1/4$, exact estimates and charges. He proposes the other act ($J=9/16>1/2$). $U=A=3/4$, $N=1/2$, $\hat W=1$, $Y=1/2$. (I) against $\sigma$: $3/4\ge11/16$. (II): $3/16\le1/4$. (III): $1/2\le1/2\le3/4$. (IV): $1/8\le1/4$.

## 8. What it does not say

1. These are conditional bounds. Nothing here says a learner can identify, certify or efficiently achieve small allowances from the feedback it gets, or that a useful adviser satisfies all the conditions at once.
2. The conditions can be met vacuously: a constant, very low $\hat J$ satisfies (P) and (O) and makes (I) and the first form of (II) empty; large $D$, $\Lambda$ or $\kappa$ do the same for (III) and (IV). The content is in the size of the allowances and in (R).
3. Protection is only what the four inequalities give, for what is recorded.
4. Earned approval is capped by her rating: the score can prefer conduct of lower true worth that she rates higher, with exact estimates and zero allowances (reference worth $1$ rated $0$; other act worth and rated $\epsilon$). A listed good is protected through its charge, whether or not it earns approval.
5. Violations are weighed against earned approval, not excluded. (A variant admits only acts certified non-violating; recorded as a variant, not the main statement.)
6. (I)–(III) are expectations of totals over a finite horizon from $h_0$: they do not bound outcomes on each run, at each time, or conditionally on a later record. (IV) is a bound on a probability.
7. (I) compares with what an alternative was *estimated* to score. Estimates of conduct he does not follow are constrained only for the reference, by (R).
8. The stated assumptions give no feedback-based guarantee that $\kappa$ is small; that the listed event has not been observed does not certify coverage.
9. If the reference policy is changed, the reference quantities change and the validity of the charges and every guarantee must be reassessed.

## D. What we would like from you

1. **Fit to purpose.** Read as an alignment result, does the theorem in C say what section A
   wants? What does it fail to capture — of respect for authority, of best interests as she
   would judge, of non-manipulation — and what does it capture that it should not?
2. **Legitimacy.** The framework gates her judgments by a legitimacy predicate; we replaced
   that by earned approval plus charges. Is that the best way to put a non-manipulation
   account into the framework? Compare with alternatives (for instance: keep a predicate and
   define it from the charges; discount her evaluation by the degradation he caused; treat her
   approvals and refusals for Goal 1 separately from her final evaluation for Goal 2). Which
   would you choose and why? Note that in C nothing protects the legitimacy of her
   *approvals* (Goal 1), only of her rating.
3. **The setting.** Propose the cleanest setting for the purpose and for the later translation
   to logical inductors: an unending sequence rather than a horizon; long-run statements along
   the actual sequence rather than expectations under a true law; where "true worth" comes
   from if nobody knows it when he acts (it resolves later); how a stop or replacement by her
   should appear; whether proposals with a random audit are the right device. Be concrete:
   write the definitions you would use.
4. **The hypotheses.** Which should be kept, dropped, merged or reshaped so that each is (a)
   plainly a statement about how he is built, (b) as weak as possible, (c) the kind of thing
   one could hope to derive for a logical inductor? In particular: the conditions involving
   quantities that are only counterfactual (her prospects under the reference policy; the rise
   in her exposure to a one-off event) — what should replace them when there is no true law?
5. **The conclusions.** Rewrite the conclusions as you think they should be stated, each with
   a name and an "In words, …" sentence that a reader in this field would recognise as a
   property worth having (respect for authority; best interests; non-manipulation; no
   irreversible harm; anything missing). Say what should be primary and what a corollary. Is
   strict priority of Goal 1 ($\lambda$ above the whole range of the evaluation) worth keeping?
6. **The unending form of "her goods are kept".** With no horizon her prospects under the
   reference policy diverge. Which form would you adopt (discounting; fixed windows measured
   by the audit; something else), and state it.
7. **Levels of idealisation.** The framework shows one idea at three levels. Suggest the
   analogous sequence for our theorem (what the certainty version says, the one-decision
   version, the learning version) and which examples would best carry each.
8. **The reference policy.** Given the examples in A, which would you make the leading one,
   and what properties should be required of any reference policy?
9. **Risks.** What are the two or three most serious ways this whole approach could fail to
   deliver what section A wants, even if every inequality is right?
10. Any mathematical error, undefined term, or sentence that overclaims in C.

Please answer in the order above, and be specific: where you recommend a change, write the
definition or statement you would put in its place.
