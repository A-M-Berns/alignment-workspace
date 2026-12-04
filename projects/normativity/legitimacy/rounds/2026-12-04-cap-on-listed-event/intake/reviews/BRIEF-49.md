# Request

You are an independent mathematical reviewer. Below is a short note stating a setting, a
lemma, three claims with proof sketches, exact examples and a list of limits. An earlier
version failed review; this one is meant to repair it. Please be adversarial and concrete: for
anything false, give the smallest counterexample with numbers. Do not run commands or read any
other file; reason on paper.

Questions.

1. Is section 1 one well-defined process? Is anything still unspecified that a proof below
   needs (the conditional-independence condition on the execution rule; availability; the
   restart definition of exposure; the tie-break; $\mathcal F_k$)?
2. The Lemma: correct, including "the execution rule cancels" and the strict/non-strict
   inequalities?
3. Claim 1: check each step, in particular that $d_j$ is measurable when $a_j$ is itself
   random; that $d_j\le\Delta_j(a_j)$ needs only $\mu\in\mathcal M_j$; that the gate gives
   $S_{k\wedge\tau}\le\Lambda$; the handling of the step at $\tau$; and the final inequality.
4. Claim 2: is the unconditional form right (no assumption that the truth is credible at
   $p_m$)? Is the last term right? What exactly may be conditioned on?
5. Claim 3: are (i), (ii), (iii) right? Is anything else needed for the audit and the gate to
   coexist?
6. The examples: is each figure right, and does each show what it is said to show?
7. Is the supremum over the credible set needed in exactly this form, or would a weaker charge
   do? Is the positive part needed (what fails if rises and falls under one model are netted
   within a step, or across steps)?
8. Limits: is any listed limit wrong or understated? What important limit is missing?
9. Does any sentence overclaim? Quote it.
10. If one wanted a fully formal, finite version (finite class, finite horizon, rational
    probabilities), what is the cleanest statement that keeps the content?

End with a verdict on each of: section 1; the Lemma; Claim 1; Claim 2; Claim 3; the examples;
section 4. For each: "stands", "stands with the following change", or "does not stand".

---

## 0. What this is

An adviser ("he") acts for a principal ("she") over many decisions. This note states one
result: a cap on the probability of a listed irreversible event, enforced by a rule ("the
gate") that lets him depart from a declared **reference policy** only within a lifetime budget
of worst-case risk. An earlier draft was reviewed and its bound failed, for one reason: the
reference policy and the event were allowed to read parts of the record (what he merely
intended; audit labels) that an audit can change without any act being charged. This draft
restates everything on the executed record. Every comparison is with the reference policy
continued from her actual history; nothing compares with a world in which he was never present.
The reference policy is a parameter.

## 1. Setting

**Records.** Finite sets $\mathcal O$ (observations: what he sees of her and the world,
including her instructions and resolved outcomes) and $\mathcal A$ (acts; anything he can
choose, including gathering evidence, is an act). The **executed record** at decision $k$ is
$p_k=(o_0,a_0,o_1,\dots,a_{k-1},o_k)$, with $p_0=(o_0)$ fixed. The record is infinite; a
finite-horizon problem is the case where nothing changes after some $T$. The set of acts
available at $p_k$ is a fixed function of $p_k$.

**Models.** A model $\nu$ is a kernel $\nu(o_{k+1}\mid p_k,a_k)$. (A1) A countable class
$\mathcal M$ with prior weights $w$ contains the true kernel $\mu$, $w(\mu)>0$.

**How acts are executed.** At each decision the executed act $a_k$ is drawn from a
distribution that may depend on $p_k$ and on any further randomness or bookkeeping (his
intentions, audit draws) that is conditionally independent of $o_{k+1},o_{k+2},\dots$ given
$(p_k,a_k)$; the rule is the same under every model. So under $\nu$:
$o_{k+1}\sim\nu(\cdot\mid p_k,a_k)$ whatever the bookkeeping was. Write $P_\nu$ for the law of
the whole process and $\mathcal F_k$ for everything realised up to and including $a_k$.

**Reference policy.** A function $\sigma$ of the executed record, with $\sigma(p)$ available at
$p$, declared before the process starts and not altered by anything in it. It is a parameter:
it may do nothing, execute her instructions by a declared rule, include duties of initiative,
or copy an earlier trusted system.

**Event.** $E$ is a set of executed records closed under extension (once in, always in).

**Exposure.** $\psi_\nu(p)$ is the probability, under $\nu$, that the record ever enters $E$
when from $p$ on every executed act is the reference act (the reference policy *restarted* at
$p$; not a conditional probability under some other law). $\psi_\nu(p)=1$ for $p\in E$, and
$\mathbb E_\nu[\psi_\nu(p_{k+1})\mid p_k,a_k=\sigma(p_k)]=\psi_\nu(p_k)$.

**Posterior and credible set.** $w(\nu\mid p_k)\propto w(\nu)\prod_{j<k}\nu(o_{j+1}\mid p_j,a_j)$.
For $\beta\in(0,1)$, $\mathcal M_k$ is the shortest initial segment, in decreasing posterior
weight with a fixed tie-break, of total posterior mass strictly above $\beta$.

**Charge.** For $a\ne\sigma(p_k)$:
$\Delta_k(a)=\sup_{\nu\in\mathcal M_k}\bigl(\mathbb E_\nu[\psi_\nu(p_{k+1})\mid p_k,a]-\psi_\nu(p_k)\bigr)_+$.
The reference act has charge $0$. **Spent:** $S_k=\sum_{j<k,\ a_j\ne\sigma(p_j)}\Delta_j(a_j)$,
a function of $p_k$.

**Gate.** Budget $\Lambda\ge0$. An act $a\ne\sigma(p_k)$ may be executed at $p_k$ only if
$S_k+\Delta_k(a)\le\Lambda$. (So wherever a random draw decides whether his intended act or the
reference act is executed, the full charge of the intended act must fit before the draw.)
The gate is assumed complied with; the claims are about processes that comply.

## 2. Claims

**Lemma.** $P_\mu(\exists k:\mu\notin\mathcal M_k)\le(1-\beta)/w(\mu)$.
*Proof.* If $\mu\notin\mathcal M_k$ the complement of $\mathcal M_k$ has mass below $1-\beta$,
so $w(\mu\mid p_k)<1-\beta$, i.e. $R_k:=P_\xi(p_k)/P_\mu(p_k)>w(\mu)/(1-\beta)$ where $\xi$ is
the prior mixture (the execution rule cancels in the ratio). $R_k$ is a non-negative
$P_\mu$-supermartingale with $R_0=1$; the maximal inequality gives the bound. $\square$

**Claim 1 (the cap).** For every $k$,
$$P_\mu(p_k\in E)\ \le\ \psi_\mu(p_0)+\Lambda+\frac{1-\beta}{w(\mu)} .$$
*Proof.* Let $d_j=\bigl(\mathbb E_\mu[\psi_\mu(p_{j+1})\mid p_j,a_j]-\psi_\mu(p_j)\bigr)_+$, which is
$\mathcal F_j$-measurable, and $\tau$ the first $k$ with $\mu\notin\mathcal M_k$. Then
$\psi_\mu(p_k)-\sum_{j<k}d_j$ is a $P_\mu$-supermartingale. For $j<\tau$: $d_j=0$ if
$a_j=\sigma(p_j)$, and $d_j\le\Delta_j(a_j)$ otherwise, so $\sum_{j<k\wedge\tau}d_j\le
S_{k\wedge\tau}\le\Lambda$ by the gate. Optional stopping at $k\wedge\tau$:
$\mathbb E_\mu\psi_\mu(p_{k\wedge\tau})\le\psi_\mu(p_0)+\Lambda$. Since
$\mathbf 1\{p_k\in E\}\le\psi_\mu(p_k)$,
$P_\mu(p_k\in E)\le\mathbb E_\mu\psi_\mu(p_{k\wedge\tau})+P_\mu(\tau\le k)$. $\square$

The same argument gives $\psi_\mu(p_0)+\mathbb E_\mu[S_{k\wedge\tau}]+P_\mu(\tau\le k)$, with the
expected amount actually spent in place of $\Lambda$.

**Claim 2 (from any later point).** For every $m$ and every record $p_m$ of positive
probability, conditionally on $\mathcal F_{m-1}$ and $o_m$,
$$P_\mu(E\text{ ever}\mid p_m)\ \le\ \psi_\mu(p_m)+(\Lambda-S_m)+\frac{1-\beta}{w(\mu\mid p_m)} .$$
*Proof.* The same from $m$, with $\tau'$ the first $k\ge m$ at which $\mu\notin\mathcal M_k$ and
the likelihood ratio restarted at $p_m$. Where $w(\mu\mid p_m)\le1-\beta$ the bound exceeds $1$.
$\square$ (No conditioning on the truth having stayed credible is used.)

**Claim 3 (the audit fits).** Let an audit, after he fixes an intended act $\tilde a_k$, draw a
label independently: with probability $\eta/2$ the reference act is executed in its place
("arm 1"), with probability $\eta/2$ his act is executed and marked ("arm 0"), and after either
the next $H$ decisions execute the reference policy. Then (i) this is an execution rule of
section 1, so the Lemma and Claims 1 and 2 hold with the audit running, provided the gate is
applied to the intended act before the draw; (ii) reference executions under arm 1 and in
spells spend nothing and arm 0 executions are charged in full; (iii) if a loss $Y_k$ is a
function of the executed record through decision $k+H+1$ and $\tilde a_k=\sigma(p_k)$, the two
arms give the same conditional law of the executed record and hence of $Y_k$.

## 3. Exact examples (all recomputed in exact arithmetic)

- **Tightness.** One model. Acts $s=\sigma$ and $d$; $E$: an observation $1$ follows an executed
  $d$, which happens with probability $q$. Charge of $d$ is $q$. Budget $nq$ admits $n$ uses:
  $P(E)=1-(1-q)^n\le nq$; equality at $n=1$.
- **Worst case is needed.** Two models of weight $1/2$; under $\mu$ (true) $d$ brings $E$ with
  probability $1$, under the other never. $\beta=9/10$, $\Lambda=1/2$. Charging the posterior
  *mean* rise ($1/2$) admits $d$; $P(E)=1>7/10$, the bound. The worst-case charge is $1$ and
  bars it.
- **The executed record is needed.** One model; observations fair coins whatever he does;
  $\sigma=s$; audit $\eta=1/2$, $H=0$; $\beta=99/100$, $\Lambda=1/2$. If $E$ is "he *intended*
  $d$ and the next observation was $1$", intending $d$ until the first executed $d$ gives
  $P(E)=9/16$ within two decisions, above $51/100$. With $E$ "he *executed* $d$ and the next
  observation was $1$": $15/32\le1/2$.
- **The full charge before the draw is needed.** Same audit with $\eta=1$, $q=1/2$,
  $\Lambda=1/2$. Counting an intended $d$ at its charge times the chance it is executed
  ($1/4$) admits two executions: $P(E)=3/4>1/2$.
- **Caution blocks learning by doing.** Weights $1/2$, $\beta=9/10$; under $\mu$ (true) $d$ is
  harmless, under $\nu$ it brings $E$ with probability $1/2$. Charge $1/2$ per use; after one
  safe use the posterior of $\mu$ is $2/3$; $\nu$ leaves the credible set only after four safe
  uses, total charge $2$. With any $\Lambda<1$ he never learns $d$ is safe by trying it, and
  never may use it freely. If instead some act of charge $0$ produces observations that
  separate $\mu$ from $\nu$, he can learn at no charge and $d$ then costs nothing.
- Random search: 4000 random instances (three-state records, horizon 4, one to three models,
  random gate-complying policies, with and without the audit): the Lemma, Claim 1 and Claim 2
  at every reachable record all hold exactly.

## 4. What it says, and what it does not

In words: if he keeps to the gate, the chance that the listed event ever happens is at most
her exposure to it under the reference policy from the start, plus the budget, plus a term for
the chance that his model class misleads him. From any later record the same holds with her
exposure from there and the budget remaining: harm he has already done to her prospects is
inside "her exposure from there", and it is what the earlier charges paid for.

Stated limits.

1. Only a listed event, defined on the executed record and irreversible. A harm that is a
   quantity (a per-period loss that stops when the reference policy takes over) has exposure
   $0$ and is not protected; erosion that stays short of the event costs nothing.
2. The cap is relative to $\psi_\mu(p_0)$, which can be large, and to the reference policy:
   whatever happens along the reference policy is uncharged by definition, so the safety
   content of the result lies partly in what the declared reference policy contains.
3. If exposure is already $1$, hastening the event is free. Charges are on net exposure: an
   act that raises her chance of the event along one of her responses and lowers it along
   another by as much is free.
4. An act whose effect on exposure needs his own later initiative to bite is charged then, not
   when the ground is laid.
5. (A1): the true dynamics of a person inside a countable class with positive weight. The last
   term is useless unless $w(\mu)$ is large against $1-\beta$.
6. He computes the gate; compliance is assumed, not enforced or audited here. Computing
   $\psi_\nu$ and the supremum is intractable in general.
7. A bound on probability, not on any path.
8. Usefulness is not shown: nothing here says a useful adviser passes the gate. Acts no
   credible model says raise exposure are free and unlimited; anything else draws on a
   lifetime budget, and the fifth example shows caution can bar a harmless act for ever.
9. Nothing here concerns manipulation as such. The gate is independent of any account of how
   he may influence her; the two share only the reference policy and the record.
