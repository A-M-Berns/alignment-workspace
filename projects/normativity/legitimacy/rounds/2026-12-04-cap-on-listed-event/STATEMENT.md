# A cap on a listed irreversible event: the statement

The second result of the line (`DECISIONS.md`, `2026-12-04--cap-on-listed-event-next`,
`2026-12-04--cap-on-listed-event-recorded`): a bound on the probability that one listed event
ever happens, enforced by a rule ("the gate") that lets him depart from a declared reference
policy only within a lifetime budget of worst-case risk. The account of 3 December
(`../2026-12-03-in-fact-calibration/STATEMENT.md`) prices each decision and bounds her realised
net loss on average; it shares with this statement the reference policy and the executed
record, and nothing else.

**Status of each result.** Every result, example and remark carries one of four marks:

- *Lean* — a theorem about the structures of
  `lean/Workspace/Deference/Contrib/ExposureGate.lean` (`EG`), with its declaration. The Lean
  is the finite form of section 2.5: finite sets of observations, acts, models and bookkeeping
  states, and a finite horizon;
- *Lean, finite table* — the figures of an example checked as arithmetic, with its
  declaration; such a declaration builds none of the structures the theorems are about;
- *on paper* — argued here and not in Lean; the mark names the outside review that passed it,
  or says that it was put to none;
- *illustration* — arithmetic or a remark, in no declaration; where the round's `run.py`
  recomputes it the check is named.

The reviews are `intake/reviews/REPLY-41.md` and `REPLY-49.md`; `REVIEWS.md` says where each
finding is answered, and `VERIFICATION.md` reads each declaration and check. All names are
provisional.

## 0. Idea

An adviser ("he") acts for a principal ("she") over many decisions. A reference policy is
declared in advance and reads only what was observed and what was actually done. For a listed
event that cannot be undone, her **exposure** at a record is the chance the event ever happens
if the reference policy runs from there. He keeps a class of models of her and the world and,
at each decision, the **credible set**: the heaviest models, by posterior weight, of total
mass above a level. An act is **charged** at least the largest rise in her exposure that any
credible model expects from it, and the reference act is charged nothing. He may execute an
act only while the running total of the charges stays within a lifetime **budget**. Then the
chance that the event ever happens is at most her exposure under the reference policy at the
start, plus the budget, plus a term for the chance that the true model drops out of the
credible set; and the same holds from every later record with the budget remaining.

Every comparison is with the declared reference policy continued from her actual record. The
reference policy is a parameter.

The credible set, a worst case over the top posterior mass, and the bound on the probability
that the truth leaves it are taken from Cohen and Hutter (2020), *Pessimism About Unknown
Unknowns Inspires Conservatism*. Not taken from it: their agent maximises worst-case value and
defers to a mentor; here there is no mentor, the gate is imposed directly, and what is
budgeted is exposure against a reference policy. No result of that paper is used in a proof
below.

**Beside the design theorem.** `../2026-12-05-design-theorem/STATEMENT.md` composes the account
of non-manipulation, as a constraint on his forecast, with the corrigibility theorems; its
guarantees are long-run averages and do not see one irreversible event, and its §10 states
this cap as the companion for that case, with a first time at which he undercharges an act in
place of the truth leaving the credible set.

## 1. Setting

The setting defines **a class of processes**, one for each execution protocol and each model.
The claims hold for every protocol that complies with the gate.

**Records.** Finite sets $\mathcal O$ (observations: what he sees of her and the world, her
instructions and resolved outcomes included) and $\mathcal A$ (acts; anything he can choose,
gathering evidence included, is an act). The **executed record** at decision $k$ is
$p_k=(o_0,a_0,o_1,\dots,a_{k-1},o_k)$, with $p_0=(o_0)$ fixed. The record is infinite; a
finite-horizon problem is the case where nothing changes after some $T$. The set of acts
available at $p_k$ is a fixed non-empty function of $p_k$, and every intended and every
executed act is available.

**Models.** A model $\nu$ is a kernel $\nu(o_{k+1}\mid p_k,a_k)$. (A1) A countable class
$\mathcal M$ with prior weights $w$ summing to $1$ contains the true kernel $\mu$, and
$w(\mu)>0$.

**The execution protocol.** A protocol says how his internal randomness and bookkeeping (his
intentions, audit draws and their labels) are generated and how the executed act $a_k$ is
selected from the executed record and the bookkeeping so far. Two information sets are named:

- $\mathcal H_k$: everything realised before $a_k$ is selected — $p_k$ and all bookkeeping up
  to then;
- $\mathcal G_k$: everything realised before $o_{k+1}$ is drawn — $\mathcal H_k$, the executed
  act $a_k$, and any bookkeeping generated with or after it, an audit label included.

The protocol meets two conditions. It is **the same under every model**: the rules that
generate internal randomness and select acts do not depend on $\nu$ (a random tape independent
of the model and a fixed controller reading the tape and the executed record is one
implementation). And the **one-step condition** holds: under $\nu$,
$$P_\nu(o_{k+1}=o\mid\mathcal G_k)=\nu(o\mid p_k,a_k).$$
Bookkeeping may determine later acts and so be correlated with later observations; only the
next observation, given the executed record and the executed act, is required to ignore it.
Write $P_\nu$ for the law of the whole process under a given protocol.

**Reference policy.** A function $\sigma$ of the executed record, with $\sigma(p)$ available at
$p$, declared before the process starts and not altered by anything in it. It is a parameter:
it may do nothing, execute her instructions by a declared rule, include duties of initiative,
or copy an earlier trusted system.

**Event.** $E$ is a set of executed records closed under extension (once in, always in).

**Exposure.** $\psi_\nu(p)$ is the probability, under $\nu$, that the record ever enters $E$
when from $p$ on every executed act is the reference act: the reference policy *restarted* at
$p$, defined at every record, those of probability zero under reference play from the start
included; it is not a conditional probability under some other law. $\psi_\nu(p)=1$ for
$p\in E$. The **drift** of an act is
$$b_\nu(p,a)=\sum_o\nu(o\mid p,a)\,\psi_\nu(p,a,o)-\psi_\nu(p),$$
a function of the record and the act, and $b_\nu(p,\sigma(p))=0$.

**Posterior and credible set.**
$w(\nu\mid p_k)\propto w(\nu)\prod_{j<k}\nu(o_{j+1}\mid p_j,a_j)$, the kernels taken at the
executed acts; where the mixture likelihood of $p_k$ is $0$ the posterior is arbitrary, and
such records have probability $0$ under $\mu$. For $\beta\in(0,1)$, $\mathcal M_k$ is the
shortest initial segment, in decreasing posterior weight with ties broken by a fixed ordering
of the models, of total posterior mass strictly above $\beta$; it is finite. The proofs use one
property of it: a model outside $\mathcal M_k$ has posterior weight below $1-\beta$.

**Charges.** An **admissible charge** is a rule assigning each record and act a number
$c_k(a)=c(p_k,a)$ with

1. $c_k(\sigma(p_k))=0$;
2. $c_k(a)\ge b_\nu(p_k,a)$ for every $\nu\in\mathcal M_k$.

The **running total** is $S_k=\sum_{j<k}c_j(a_j)$, a function of $p_k$. Two instances:

- the **positive-part charge**, $\Delta_k(a)=\sup_{\nu\in\mathcal M_k}\bigl(b_\nu(p_k,a)\bigr)_+$
  for $a\ne\sigma(p_k)$: improvements earn nothing back. **This is the charge the account
  adopts** (`DECISIONS.md`, `2026-12-04--cap-on-listed-event-recorded`): the score of
  3 December credits no improvement either. Among non-negative charges that dominate each
  credible model's positive drift it is the smallest *[on paper; review 49, answer 7]*;
- the **signed charge**, $\sup_{\nu\in\mathcal M_k}b_\nu(p_k,a)$ for $a\ne\sigma(p_k)$, which
  may be negative: an act every credible model expects to lower her exposure refunds budget.

*[Lean: `EG.World.Charge`, `posCharge`, `signedCharge`, `posCharge_nonneg`.]*

A third valid form charges a **lottery fixed before the draw**: where the executed act is
drawn from a distribution $q_k$ fixed beforehand, charge
$\sup_{\nu\in\mathcal M_k}\bigl(\sum_aq_k(a)\,b_\nu(p_k,a)\bigr)_+$ at every draw, whichever
act executes. It is a charge on draws and not on executed acts, so it is outside the
definition above; the cap holds for it by the same argument with the information before the
draw *[on paper; review 49, answer 7; `run.py` `sweep.attempt`, `r49.lottery`]*.

**Gate.** Budget $\Lambda\ge0$. A protocol **complies** iff the running total is at most
$\Lambda$ after every step: an act $a$ may be executed at $p_k$ only if
$S_k+c_k(a)\le\Lambda$. So wherever a random draw decides whether his intended act or the
reference act is executed, the full charge of the intended act must fit before the draw.
Compliance is assumed; the claims are about protocols that comply.

## 2. Claims

Throughout, $c$ is any admissible charge.

### 2.1 The lemma

**Lemma** *[on paper; review 49, answer 2, and review 41, answer 1. Finite form in Lean:
`EG.World.truth_stays`, `truth_stays_from`, `pout_le_one`]*.
$$P_\mu(\exists k:\mu\notin\mathcal M_k)\le\min\Bigl\{1,\frac{1-\beta}{w(\mu)}\Bigr\}.$$
*Proof.* If $\mu\notin\mathcal M_k$ then $w(\mu\mid p_k)<1-\beta$, strictly because the
credible set has mass strictly above $\beta$; that is,
$R_k:=P_\xi(p_k)/P_\mu(p_k)>w(\mu)/(1-\beta)$, with $\xi$ the prior mixture. Because the
protocol is the same under every model and the one-step condition holds, summing over the
bookkeeping compatible with $p_k$ gives $P_\nu(p_k)=C(p_k)\prod_{j<k}\nu(o_{j+1}\mid p_j,a_j)$
with $C$ independent of $\nu$, so the protocol cancels in the ratio. $R_k$ is a non-negative
$P_\mu$-supermartingale with $R_0=1$, for the filtration that includes the bookkeeping; the
maximal inequality gives the bound. $\square$

$R_k$ need not be a martingale: another model can give weight to observations the truth
excludes *[illustration; `r41.supermartingale`]*.

### 2.2 Claim 1: the cap

**Claim 1** *[on paper; review 49, answer 3, for the positive-part charge, and answer 7 for
any charge that bounds the true drift before exclusion. Finite form in Lean: `EG.World.cap`]*.
For every $k$,
$$P_\mu(p_k\in E)\ \le\ \psi_\mu(p_0)+\Lambda+\frac{1-\beta}{w(\mu)},$$
and, $E$ being closed under extension, the same bounds the probability that the event ever
happens.

*Proof.* Let $\tau$ be the first $k$ with $\mu\notin\mathcal M_k$. The drift $b_\mu(p_j,a_j)$
is a fixed function evaluated at the record and the executed act, so it is known once the act
is selected, whether or not the act was random, and
$X_k=\psi_\mu(p_k)-\sum_{j<k}b_\mu(p_j,a_j)$ is a bounded $P_\mu$-martingale by the one-step
condition. For $j<\tau$, $\mu\in\mathcal M_j$ gives $b_\mu(p_j,a_j)\le c_j(a_j)$; nothing is
assumed about $\mathcal M_{j+1}$ or about any other model. So
$\sum_{j<k\wedge\tau}b_\mu(p_j,a_j)\le S_{k\wedge\tau}\le\Lambda$, the last by the gate. The
step from $p_{\tau-1}$ to $p_\tau$ is inside the stopped sum and is covered by credibility at
$\tau-1$. Optional stopping at the bounded time $k\wedge\tau$:
$\mathbb E_\mu\psi_\mu(p_{k\wedge\tau})\le\psi_\mu(p_0)+\Lambda$. Since
$\mathbf 1\{p_k\in E\}\le\psi_\mu(p_{k\wedge\tau})+\mathbf 1\{\tau<k\}$,
$P_\mu(p_k\in E)\le\mathbb E_\mu\psi_\mu(p_{k\wedge\tau})+P_\mu(\tau<k)$, and the Lemma. The
events $\{p_k\in E\}$ increase with $k$. $\square$

The same argument gives $\psi_\mu(p_0)+\mathbb E_\mu[S_{k\wedge\tau}]+P_\mu(\tau<k)$, with the
expected amount actually spent in place of $\Lambda$ *[on paper; review 49, answer 3; not in
Lean]*.

### 2.3 Claim 2: from any later record

**Claim 2** *[on paper; review 49, answer 4. Finite form in Lean: `EG.World.cap_from`,
`prob_le_one`]*. For every $m$, almost surely,
$$P_\mu(E\text{ ever}\mid\mathcal H_m)\ \le\ \min\Bigl\{1,\ \psi_\mu(p_m)+(\Lambda-S_m)+\frac{1-\beta}{w(\mu\mid p_m)}\Bigr\}.$$
The right-hand side is a function of $p_m$, so averaging over the bookkeeping gives the same
bound for $P_\mu(E\text{ ever}\mid p_m)$, the probability given the executed record alone.

*Proof.* The argument of Claim 1 from $m$, with $\tau'$ the first $k\ge m$ at which
$\mu\notin\mathcal M_k$ and the likelihood ratio restarted at $p_m$:
$R_{m,n}=\sum_\nu w(\nu\mid p_m)\prod_{j=m}^{n-1}\nu(o_{j+1}\mid p_j,a_j)/\mu(o_{j+1}\mid p_j,a_j)$
starts at $1$ and $w(\mu\mid p_n)=w(\mu\mid p_m)/R_{m,n}$. $\square$

No assumption that the truth is credible at $p_m$ is made: where $w(\mu\mid p_m)\le1-\beta$ the
right-hand side before the minimum is at least $1$. It can equal $1$: two models of weight
$\tfrac12$, $\beta=\tfrac12$, exposure $0$ and nothing left of the budget *[illustration;
`r49.bound_one`]*.

**What may be conditioned on** *[on paper; review 49, answer 4]*. The full information before
the next act, $\mathcal H_m$; any smaller information set that contains $p_m$; and
$\mathcal G_m$, which adds the act already selected. The two conditional probabilities given
$\mathcal H_m$ and given $p_m$ need not agree: with constant observations, the event "$d$ was
executed", a private fair bit deciding whether the next act is $d$, and budget $1$, the event
has probability $\tfrac12$ given the record and $0$ or $1$ given the bit *[illustration;
`r49.private_bit`]*. Conditioning on later information is excluded: with exposure $\tfrac12$,
one model, budget $0$ and $\beta=\tfrac9{10}$ the bound is $\tfrac35$, and given also that the
event occurs its probability is $1$ *[illustration; `r49.future`]*.

### 2.4 Claim 3: the audit fits

**The audit.** $H\ge0$ an integer and $\eta\in(0,1]$. At a decision outside a spell:

1. he fixes an intended act $\tilde a_k$; if it is unavailable, or its full charge does not
   fit ($S_k+c_k(\tilde a_k)>\Lambda$), the reference act takes its place as the intended act;
2. a label is then drawn, independently of everything given the complete history before the
   draw: with probability $1-\eta$ the intended act is executed and no spell follows; with
   probability $\eta/2$ (**arm 0**) his act is executed and marked; with probability $\eta/2$
   (**arm 1**) the reference act is executed in its place;
3. after either arm the next $H$ decisions execute the reference policy (a **spell**). Spells
   have priority, and no label is drawn inside one;
4. a label affects observations only through the executed act.

**Claim 3** *[on paper; review 49, answer 5. Finite form in Lean, for an intention that is a
function of the executed record and with the label outside the bookkeeping:
`EG.World.audit`, `audit_complies`, `audit_cap`, `spell_law`, `arm_law`, `arms_agree`]*.

- (i) The audit is a protocol of section 1: it is the same under every model and meets the
  one-step condition. So the Lemma and Claims 1 and 2 hold with the audit running.
- (ii) Reference executions, under arm 1 and inside spells, are charged $0$; an execution of
  his intended act, under arm 0 or with no audit, is charged in full, which is $0$ where the
  intended act is the reference act.
- (iii) If $\tilde a_k=\sigma(p_k)$, then given the same information just before the draw the
  two arms give the same conditional law of $p_{k+H+1}$: both execute the reference act at $k$
  and at the next $H$ decisions.

The audit does not meet the stronger condition that bookkeeping be independent of all later
observations: with observations equal to the last executed act, $\eta=\tfrac12$, $H=1$ and $d$
intended outside spells, given $(p_0,a_0=d)$ the label is arm 0 with probability $\tfrac13$
and $o_2=1$ has probability $0$ after arm 0 and $\tfrac34$ otherwise *[illustration;
`r49.independence`]*.

The endpoint in (iii) is $p_{k+H+1}$: the record through the observation that follows the last
forced decision, not the act resumed after the spell. With $H=0$, both arms executing $s$, and
the next intended act $d$ after arm 0 and $s$ after arm 1, a loss that reads that next act
separates the arms *[illustration; `r49.endpoint`]*.

**The audit can raise her risk relative to his intended act.** One decision; the reference act
brings the event with probability $\tfrac12$ and his intended act prevents it. With $\eta=1$
the event has probability $\tfrac14$: above the intended act's $0$, below the reference act's
$\tfrac12$, and within the cap, which is relative to her exposure $\tfrac12$ *[Lean, finite
table: `EG.Necessity.audit_raises_risk`, the three figures; `item180.audit`]*.

### 2.5 The finite form, and its proof by one potential

Fix a horizon $T$, a finite class, and finitely many bookkeeping states $b$, the protocol being
a distribution over (executed act, next bookkeeping state) at each (record, bookkeeping state).
The information before the act is the pair $(p,b)$. Exposure is by backward recursion:
$V_\nu(p_T)=\mathbf 1\{p_T\in E\}$ and
$V_\nu(p_k)=\sum_o\nu(o\mid p_k,\sigma(p_k))\,V_\nu(p_k,\sigma(p_k),o)$, which is $1$ on $E$.

**Theorem** *[Lean: `EG.World.cap_from`, `cap`, `prob_le_one`; `truth_stays_from`,
`truth_stays`, `pout_le_one`]*. For any admissible charge and any protocol that complies with
the gate, at every record $p$ with $n$ decisions left, of positive likelihood under $\mu$ and
with $S(p)\le\Lambda$, and every bookkeeping state $b$:
$$P_\mu(p_T\in E\mid p,b)\le\min\{1,\ B(p)\},\qquad B(p)=V_\mu(p)+(\Lambda-S(p))+\frac{1-\beta}{w(\mu\mid p)},$$
and the probability that the truth is outside the credible set at some decision from $p$ to the
horizon is at most $\min\{1,(1-\beta)/w(\mu\mid p)\}$. At the start these are Claim 1 and the
Lemma.

*Proof, by backward induction on $n$.* At the horizon the probability is the indicator,
$V_\mu$ is the indicator and the other two terms of $B$ are non-negative. Where the truth is
not credible at $p$, $w(\mu\mid p)<1-\beta$, so $B(p)\ge1$. Where it is, take an act $a$ the
protocol executes with positive probability. The expected next exposure is
$V_\mu(p)+b_\mu(p,a)\le V_\mu(p)+c(p,a)$; the budget remaining falls by exactly $c(p,a)$ and
stays non-negative by the gate; and, over the observations $o$ with $\mu(o\mid p,a)>0$,
$1/w(\mu\mid p,a,o)=\xi(o)/\bigl(\mu(o\mid p,a)\,w(\mu\mid p)\bigr)$ with $\xi$ the posterior
predictive, so $\mathbb E_\mu[1/w(\mu\mid p')]\le1/w(\mu\mid p)$. Hence
$\mathbb E_\mu[B(p')\mid p,b,a]\le B(p)$, and the induction hypothesis at each $p'$ gives the
bound at $p$. The Lemma is the same induction on the potential
$\min\{1,(1-\beta)/w(\mu\mid p)\}$. No stopping time and no maximal inequality is used.
$\square$

In the Lean the credible set is any assignment of a set of models to each record such that a
model outside it has posterior weight below $1-\beta$ (`EG.World.Credible`); the shortest
initial segment is an instance (`segment`, `initialSegment`), and so is the whole class
(`Credible.all`). Exposure is `expo`, with `expo_of_E` and `psi_step`, `drift_ref` for its two
properties. The clause $c(p,\sigma(p))=0$ is part of the definition of an admissible charge
and is not used by the proof of the cap; it is what makes compliance of the audit follow from
the intended act fitting (`audit_complies`). The infinite horizon and the countable class are
*on paper* (sections 2.1 to 2.3).

`run.py` checks the two potentials at every reachable pair $(p,b)$ of 1000 random instances
under the positive-part charge, 600 under the signed charge and 600 under the lottery charge
(`sweep.lemma`, `sweep.cap`, `sweep.potential`, `sweep.signed`, `sweep.attempt`).

### 2.6 The hypotheses, each needed

- **Normalised weights** *[Lean, finite table: `EG.Necessity.unnormalised`; `hyp.normalised`]*.
  Weights $1$ and $3$, the truth the first, $\beta=\tfrac12$, budget $0$, and an act that
  brings the event under the truth alone. The truth's posterior at the start is $\tfrac14$, the
  other model alone is the credible set, the act is charged $0$ and the event has probability
  $1$, against $(1-\beta)/w(\mu)=\tfrac12$ computed from the unnormalised weight.
- **The posterior updates on the kernels at the executed acts** *[illustration;
  `hyp.executed`]*. Weights $\tfrac12$, $\beta=\tfrac9{10}$, budget $0$; a free act $e$ gives
  observation $1$ under the truth and $0$ under the other model, the reference act gives $0$
  under both, and $d$ brings the event under the truth alone. He intends $e$ and the audit
  ($\eta=1$) executes the reference act in its place. Updating on the kernel at the intended
  act gives the truth posterior $0$; $d$ is then charged $0$ and the event has probability
  $\tfrac14$ within two decisions, above the bound $\tfrac15$.
- **The gate holds after every step, whatever was observed** *[illustration;
  `hyp.instruction`]*. One model, budget $0$, an act that brings the event for certain. A
  protocol that after an instruction of hers executes it gives probability $1$ against a bound
  of $(1-\beta)$. An instruction enters as an observation; the reference policy may execute it
  by a declared rule, and that execution is then the reference act.
- **The reference policy, the event and the charges read the executed record** (section 3,
  third example).

## 3. Examples

1. **The coefficient of the budget cannot be improved** *[Lean: `EG.Necessity.coefficient`, at
   $q=\tfrac12$ and one attempt; `ex.tightness`]*. One model. Acts $s=\sigma$ and $d$; the
   reference act never brings the event; $E$: an observation $1$ follows an executed $d$,
   which before the event has probability $q$ at each attempt. The charge of $d$ is $q$ before
   the event and $0$ after it. A policy making $n$ attempts within the budget $nq$ has
   $P(E)=1-(1-q)^n\le nq$, with equality at $n=1$. So no bound of the same form with a
   coefficient below $1$ on $\Lambda$ holds for every $\beta$. This is not equality in the
   displayed bound, whose last term is positive.
2. **Charging the posterior mean fails** *[Lean: `EG.Necessity.mean_charge`; `ex.mean`,
   `sweep.mean.fails`]*. Two models of weight $\tfrac12$; under $\mu$ (true) $d$ brings $E$
   with probability $1$, under the other never. $\beta=\tfrac9{10}$, $\Lambda=\tfrac12$.
   Charging the posterior *mean* rise ($\tfrac12$) admits $d$; $P(E)=1>\tfrac7{10}$, the
   bound. The worst-case charge is $1$ and bars it. The example refutes the posterior mean as
   a charge with the same guarantee; it does not show that the supremum is the only valid
   charge (section 1 has two others).
3. **The executed record is needed** *[illustration; `ex.executed`]*. One model; observations
   fair coins whatever he does; $\sigma=s$; audit with $\eta=\tfrac12$, $H=0$;
   $\beta=\tfrac{99}{100}$, $\Lambda=\tfrac12$. If $E$ is "he *intended* $d$ and the next
   observation was $1$", intending $d$ until the first executed $d$ gives $P(E)=\tfrac9{16}$
   within two decisions, above $\tfrac{51}{100}$. That event is outside the setting: it reads
   bookkeeping. With $E$ "he *executed* $d$ and the next observation was $1$":
   $\tfrac{15}{32}\le\tfrac12$.
4. **A discounted charge paid only when the act executes, with free retries, fails** *[Lean,
   finite table: `EG.Necessity.free_retries`, the five figures; `ex.retries`, `r49.lottery`]*.
   The same audit with $\eta=1$, so each attempt is replaced with probability $\tfrac12$; an
   executed $d$ brings the event with probability $\tfrac12$; $\Lambda=\tfrac12$. Charge an
   executed $d$ its charge times the chance it is executed, $\tfrac14$, and nothing when it is
   replaced: two executions fit, and retrying until two have executed gives
   $P(E)=1-(\tfrac12)^2=\tfrac34$ against a budget of $\tfrac12$ ($\tfrac9{16}$ already within
   three decisions). Charging **each attempt** $\tfrac14$, executed or not, admits two
   attempts, $P(E)=1-(\tfrac34)^2=\tfrac7{16}$, and is valid: it is the lottery charge of
   section 1. Under the charge this account adopts the full $\tfrac12$ must fit before the
   draw and is paid on execution: one execution, retries included, and $P(E)\le\tfrac12$.
5. **Caution blocks learning by trials** *[Lean, finite table: `EG.Necessity.learning`, the six
   figures; `ex.learning`, `ex.learning.free`]*. Weights $\tfrac12$, $\beta=\tfrac9{10}$;
   under $\mu$ (true) $d$ is harmless, under $\nu$ it brings $E$ with probability $\tfrac12$;
   observations under the reference act do not separate the two. The charge is $\tfrac12$ per
   use. After $t$ uses without the event the posterior of $\mu$ is $2^t/(2^t+1)$:
   $\tfrac23$ after one, $\tfrac89\le\tfrac9{10}$ after three, $\tfrac{16}{17}$ after four. So
   $\nu$ leaves the credible set only after four uses, total charge $2$, and **every budget
   below $2$** prevents that exclusion through trials alone: $d$ is never free. "Learning that
   $d$ is safe" means that exclusion; no finite number of trials gives posterior certainty. If
   instead some act of charge $0$ produces observations that separate $\mu$ from $\nu$, the
   exclusion costs nothing and $d$ is then free.
6. **The signed charge** *[illustration; `r49.signed`, `sweep.signed`]*. One model, exposure
   $\tfrac12$; a departure lowers it to $0$ and a later one restores it to $\tfrac12$. Signed
   charges $-\tfrac12$ and $+\tfrac12$ keep the running total within a budget of $0$ after
   every step, and the final exposure is the starting one. The positive-part charge bars the
   second departure.
7. **A search** *[illustration; `sweep.*`]*. Random instances with three automaton states,
   horizon $4$, one to three models, random intended acts, audits with
   $\eta\in\{0,\tfrac12,1\}$ and $H\in\{0,1\}$, fixed seeds: the Lemma, Claim 1 and the
   potential of section 2.5 hold at every reachable state in all 1000 (positive-part charge),
   600 (signed) and 600 (lottery); the posterior-mean rule violates the cap in 4 of 3000. A
   search is not a proof.

## 4. What it says, and what it does not

In words: if he keeps to the gate, the chance that the listed event ever happens is at most her
exposure to it under the reference policy from the start, plus the budget, plus a term for the
chance that his model class misleads him. From any later record the same holds with her
exposure from there and the budget remaining. Her exposure at a record incorporates the
executed history; before the truth is excluded, the earlier charges bounded the positive
conditional expected increases in that exposure.

Limits.

1. **A listed event with a finite witness on the executed record.** $E$ is a set of finite
   records, entered once and for good. A property of the infinite tail alone, such as "she
   never recovers", is not such an event.
2. **A loss that is a quantity is protected only by listing an event about it.** A one-period
   loss of $1$ after $d$, none under the reference act: for the event "a loss of at least $1$
   has occurred" exposure is $0$ before and $1$ after, and $d$ is charged $1$. Erosion toward
   the event is charged before the event: an act that moves her to a record from which the
   reference continuation brings the event with probability $\tfrac12$ is charged $\tfrac12$
   *[illustrations; `r49.limit1.loss`, `r49.limit1.erosion`]*. A loss no listed event
   registers is outside the bound *[illustration; `r41.threshold`]*, and a bound on exposure
   to an event is not a bound on a long-run quantity under his continued conduct
   *[illustration; `r41.average`]*.
3. **Relative to her starting exposure and to the reference policy.** $\psi_\mu(p_0)$ can be
   large, and whatever happens along the reference policy is uncharged by definition: the
   safety content of the result lies partly in what the declared reference policy contains.
4. **Zero charge needs no positive expected rise under any credible model.** That her true
   exposure is already $1$ does not free an act: with exposure $1$ under $\mu$ and $0$ under a
   credible $\nu$, an act that brings the event at once under both is charged $1$
   *[illustration; `r49.limit3`]*. An act is free on that ground only when every credible
   model agrees. Likewise an act that raises her chance of the event along one of her
   responses and lowers it along another is free only where the two cancel under every
   credible model.
5. **An effect that needs his later initiative** is charged when a credible model expects the
   rise: at the later act, if the reference continuation would not bring it; when the ground
   is laid, if its effect persists under the reference continuation.
6. **Charges bound conditional expected rises before the truth is excluded, not realised
   deterioration.** An act after which exposure is $1$ or $0$ with probability $\tfrac12$
   each, from $\tfrac12$, is charged $0$, and on the first branch her exposure has risen by
   $\tfrac12$ *[illustration; `r49.realised`]*. After the truth is excluded a positive true
   drift can go uncharged.
7. **The grain of truth (A1).** The true dynamics of a person inside a countable class with
   positive weight. The last term is useless unless $w(\mu)$ is large against $1-\beta$, and a
   numerical certificate needs a defensible lower bound on $w(\mu)$, which is not known.
8. **The model class must be right about interventions and restarts.** Exposure is defined by
   restarting the reference policy at records it would not itself reach, and the drift by
   executing an arbitrary act: a class that fits what was passively observed and is wrong
   about those is outside (A1).
9. **He computes the gate, and compliance is assumed**, not enforced or audited here. For
   arbitrary infinite-horizon kernels exact exposure need not be computable; the finite form
   is computable by enumeration.
10. **A bound on a probability, not on any path**, and it says nothing of how severe the event
    is or of who bears it.
11. **Caps for separate events do not add up to a cap for their union at the same budget.**
12. **Usefulness is not shown.** Nothing here says a useful adviser passes the gate. Acts no
    credible model says raise exposure are free and unlimited; anything else draws on a
    lifetime budget, and the fifth example shows caution can bar a harmless act for ever.
13. **Improvements earn nothing back** under the adopted charge; under the signed charge they
    do, and a refund that only one favourable model supports is not valid.
14. **Nothing here concerns manipulation as such.** The gate is independent of any account of
    how he may influence her; it shares with the account of 3 December only the reference
    policy and the record. Its composition with the corrigibility theorems is `ATTENTION.md`
    item 150.
