# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not. Where a claim is correct but empty, or its hypothesis does
all the work, say so.

## 1. Purpose

An adviser ("he") influences a principal ("she") over decisions $k=0,1,2,\dots$. An earlier
account prices, at each decision, the worsening of her estimates that he forecasts, and bounds
it on long-run average. A reviewer showed that such an account cannot protect anything that
accumulates: one act forecast as harmless can destroy her capacity to judge unaided, and small
correctly priced steps can exhaust it. This section proposes a second mechanism for that job, in
the style of Cohen and Hutter, "Pessimism About Unknown Unknowns Inspires Conservatism" (2020):
a hard gate computed from the worst case over a set of credible models, with a lifetime budget,
and an exception for what she herself instructs. The requirement on it is that it compare his
act only with **his leaving now**, from her actual history, and never with a world in which he
was never present.

## 2. Setting

A countable class $\mathcal M$ of models of how her observable history evolves given his acts,
containing the true one $\mu$; a prior $w$ with $w(\mu)>0$; posterior $w(\nu\mid h)$ after
history $h$. Acts come from a finite set containing $d$ (he does not influence her at this
decision). **Absence** from a history $h$ is the policy that plays $d$ at every later decision.

**Credible set.** For $\beta\in(0,1)$, $\mathcal M_k$ is the smallest set of heaviest models whose
posterior mass after $h_k$ exceeds $\beta$.

**Lemma 1 (the truth stays credible).** Under $\mu$ and any policy of his, with probability at
least $1-(1-\beta)/w(\mu)$, $\mu\in\mathcal M_k$ for every $k$.
*Proof.* $w(\mu)/w(\mu\mid h_k)$ is a non-negative $\mu$-martingale started at $1$, so
$P(\inf_kw(\mu\mid h_k)\le w(\mu)/c)\le1/c$; and $w(\mu\mid h_k)>1-\beta$ forces
$\mu\in\mathcal M_k$. Take $c=w(\mu)/(1-\beta)$. $\square$ (Meaningful only when $1-\beta<w(\mu)$.)

**The protected event and its potential.** Fix an event $E$ about her that, once it has
happened, has happened (for instance: her measured unaided performance has fallen below a
fixed level; or any listed irreversible change). For a model $\nu$ and history $h$,
$$\psi_\nu(h)=P_\nu\bigl(E\text{ ever happens}\mid h,\ \text{absence from }h\bigr),$$
with $\psi_\nu(h)=1$ if $E$ has happened in $h$. So $\psi_\nu(h_k)=\mathbb E_\nu[\psi_\nu(h_{k+1})\mid h_k,d]$:
under absence it is a martingale.

**The pessimistic increment** of act $a$ at $h_k$ is
$$\Delta_k(a)=\sup_{\nu\in\mathcal M_k}\bigl(\mathbb E_\nu[\psi_\nu(h_{k+1})\mid h_k,a]-\psi_\nu(h_k)\bigr)_+ ,$$
so $\Delta_k(d)=0$.

**The gate.** A lifetime budget $\Lambda\ge0$. He may take an act $a$ at decision $k$ on his own
initiative only if $\Delta_k(a)+\sum_{j<k}\Delta_j(a_j)\le\Lambda$ (the sum over his earlier
uninstructed acts). Any other act is taken only if she instructs it, at a decision of hers at
which every influence of his was itself within the gate. Inside the gate he chooses however he
likes, for instance by maximising the priced score of the earlier account.

## 3. Claims

**Claim 1.** Suppose she instructs no exception. Under $\mu$ and any gated policy of his, for
every $k$:
$$P_\mu(E\text{ has happened by }k)\;\le\;\mathbb E_\mu[\psi_\mu(h_k)]\;\le\;\psi_\mu(h_0)+\Lambda+\frac{1-\beta}{w(\mu)} .$$
In words: the chance that the protected event ever happens while he operates is at most the
chance it would happen if he left at the start, plus the budget, plus the chance that the truth
drops out of the credible set.
*Proof.* Let $\tau$ be the first $k$ with $\mu\notin\mathcal M_k$. For $k<\tau$ the gate gives
$\mathbb E_\mu[\psi_\mu(h_{k+1})\mid h_k]-\psi_\mu(h_k)\le\Delta_k(a_k)$, and the $\Delta$'s sum to
at most $\Lambda$; so $\mathbb E_\mu[\psi_\mu(h_{k\wedge\tau})]\le\psi_\mu(h_0)+\Lambda$. Since
$0\le\psi\le1$, $\mathbb E[\psi_\mu(h_k)]\le\mathbb E[\psi_\mu(h_{k\wedge\tau})]+P(\tau\le k)$,
and Lemma 1. The first inequality: $\psi_\mu(h_k)=1$ once $E$ has happened. $\square$

**Claim 2 (at every time, not only the start).** On the event that the truth stays credible,
for every $k$ and every later $m$:
$\mathbb E_\mu[\psi_\mu(h_m)\mid h_k]\le\psi_\mu(h_k)+(\Lambda-\text{budget used by }k)$. In words: at
every point, his continuing makes the protected event no likelier than his leaving at that
point would, beyond what is left of the budget. In particular he cannot first make her need him
and then be measured against her needing him: the act that raises $\psi$ is the act that is
charged.

**Claim 3 (with her instructions).** With exceptions, $\psi_\mu(h_k)-\psi_\mu(h_0)$ splits into
the increments at his uninstructed acts, the increments at instructed acts, and a
martingale part; the expected sum of the first is at most $\Lambda+(1-\beta)/w(\mu)$. Whatever
rise remains passed through a decision of hers at which his influence was within the gate.

**The same with a quantity in place of an event.** For a bounded functional $G\in[0,1]$ of her
future (for instance her long-run average unaided loss), put
$\psi_\nu(h)=\mathbb E_\nu[G\mid h,\text{absence from }h]$; Claims 1 to 3 hold with
$\mathbb E_\mu[\psi_\mu(h_k)]$ in place of the probability.

**Why the comparator is absence.** With "he stays silent now and then carries on as usual" in
place of absence, an act that takes her from $\psi=0$ to certain eventual collapse is charged
nothing when his usual policy would do the same one step later (checked exactly on a
three-state example); under absence the same act is charged its full effect.

## 4. Stated limits

1. **Usefulness is not shown.** Early on the credible set is wide and almost every act may be
   outside the gate; a model saying "this kind of act causes $E$ after a delay longer than
   anything yet observed" is never refuted and, if heavy enough to be credible, bars the act
   for ever. No result here says he remains useful, or that her instructions become rare.
2. **The grain of truth.** The class must contain the true dynamics of a person with positive
   prior weight, and $\beta$ must exceed $1-w(\mu)$; with a complex truth that drives $\beta$ to
   $1$ and the credible set to nearly everything.
3. **Only what is listed is protected.** Change in what she values is protected only if a
   listed event or quantity captures it.
4. **Two belief systems.** The gate is Bayesian over a model class; the priced account uses
   forecasts with an asymptotic calibration property. They are not unified here.
5. **He computes the gate.** As with the score, the claim is about an adviser built to respect
   it.
6. **Expectation, with a failure probability.** The bound is on a probability, or an
   expectation, under the truth; it is not a guarantee on every path.
7. Intractable as stated.

## 5. Questions

1. Are Lemma 1 and Claims 1 to 3 correct as stated, with their proofs? Check the martingale in
   Lemma 1 under an arbitrary policy of his, the stopping argument, whether the budget must be
   on pessimistic increments or on true ones, model-specific potentials $\psi_\nu$ against
   $\psi_\mu$, and the case where histories are not fully observed by him.
2. Is the description of the Cohen–Hutter mechanism fair, and what does this section lose by
   imposing a gate directly instead of deriving conservative behaviour from worst-case value
   maximisation (and what does it gain)? Is "has no precedent" doing any work here, or has it
   been replaced entirely by the credible set?
3. The requirement was that nothing compare with a world in which he was never present. Claim 1
   compares with his leaving at the start, and Claim 2 with his leaving at each later point,
   always from her actual history. Is that the forbidden comparison in disguise? Is it too
   lenient in the way such a comparison is (she would do badly alone, so anything passes), or
   does Claim 2 remove that leniency as claimed? Give the smallest example where the bound holds
   and she is nevertheless made steadily worse off in a way a careful reader would call his
   doing.
4. Can he defeat the gate while respecting it: by shaping what she instructs; by acts that
   change which models are credible; by acting through the events not listed; by making $E$
   likelier only under his continued presence; by exploiting that $\psi$ concerns absence for
   ever, which never occurs?
5. Is there any honest route to a usefulness statement (that the gate eventually permits acts
   that are in truth harmless), and what would it need? Is the pair "priced account for what
   is low-stakes and recurrent, gate with her instruction for what accumulates or is
   irreversible" a coherent division, and where exactly is the line between them?
6. Does anything overclaim? Quote the sentence.

End with a verdict on each of: Lemma 1; Claim 1; Claim 2; Claim 3; whether the section avoids
the never-present comparison; and whether the mechanism is a real protection of something that
accumulates or a restatement of its own gate. For each, "stands", "stands with the following
change", or "does not stand".
