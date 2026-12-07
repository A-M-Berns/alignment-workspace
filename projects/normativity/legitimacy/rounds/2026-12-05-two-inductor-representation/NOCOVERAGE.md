# The one-off event with no coverage assumption: N4 in general, and T4

**Standing.** Statements marked *Lean* are declarations of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean` ("the file"): statements about kernels
on executed records at every finite number of decisions, with one right-hand side. Statements
marked *paper* are proved here and checked by no machine. Nobody outside has read this text.
Provenance `ci-only`. Every positive statement below is an additional probabilistic model and no
consequence of logical induction. All names are provisional.

## 1. Setting

**Causal form (paper).** Generation rules as `EXISTENCE.md` (D3): the environment is the
selection, execution and record rules with a law for their outside inputs; the adviser's rule
gives his proposal at episode $k$ from the prices $P_{d_k}=\Lambda(D_{\le d_k})$ and the history
$h_k$, and may use outside draws of his own. The listed event is *observed when it occurs*: a
record atom whose positive literal enters the stage on the day the event occurs and stays. The
reference plan is slot $0$; a **departure** at a history $h$ is the execution of a slot $a\neq0$.

**Kernel form (Lean).** A decision is an episode; the executed record $p$ is the list of
(executed act, observation that followed); an environment is a kernel $\kappa(p,a,\cdot)$ on a
finite observation type (`IsKer`); the event is a predicate $E$ on records closed under
extension; `pr P κ E n p b` is its probability $n$ decisions on. A `Protocol` gives a law over
(act, next bookkeeping state) from the record and the bookkeeping state and reads nothing of
the kernel; `det d` is the deterministic rule $d$. The kernel does not read the bookkeeping:
his outside draws reach the world only through the executed act.

**Between them (paper, argued).** Where the rule reads the revealed record and draws
independent of the environment's, the conditional law of the next revealed entries given the
revealed record and the executed act does not depend on the rule: a causal environment with
hidden state induces a kernel on revealed records, also when it reads his prices, a function of
the revealed stages. **Assumed of the event:** closure under extension only; `seen e` (some
observation equals `e`) is "observed when it occurs"; the witnesses use the event of
`CertifiedGate.Signal`, which the reference act cannot bring about.

## 2. N4 as proved

**Surgery.** $\kappa[S,\rho]$ is the kernel $\rho$ at the record-and-act pairs in $S$ and
$\kappa$ elsewhere (`surg`). `pt h a` is the one pair $(h,a)$; `dep ref` is every pair whose
act is not the reference act. $\mathrm{hit}_\kappa(S)$ is the probability under $\kappa$ that
the rule executes at a pair in $S$ within the next $n$ decisions (`hit`).

**Theorem N (Lean, `surg_lower`).** Let $\rho$ give the observations that complete the event
total mass at least $q$ at every pair in $S$. For every protocol, $n$, record and state,
$$q\cdot\mathrm{hit}_\kappa(S)\ \le\ \Pr\nolimits_{\kappa[S,\rho]}(E\text{ within }n).$$
The left side is computed in the unmodified environment and has the same value in the modified
one (*Lean*, `hit_surg`). *Proof.* Backward induction on $n$. At a step whose act lies in $S$
the modified kernel is $\rho$, and the event once complete has probability $1$ thereafter
(`pr_of_E`); at any other step the kernels are equal and the induction hypothesis applies.
$\square$ Nothing is used of $\kappa$ beyond its being a kernel. With `sigK e`, the kernel that
gives `e` with probability $1$, and an event that `e` completes, $q=1$ (`sigK_bad`).
**"Agrees on everything revealed":** the two kernels are equal at every pair outside $S$, so a
record no step of which was taken at a pair in $S$ has the same likelihood under both (*Lean*,
`lik_surg`); for $S=\{(h,a)\}$ they differ only in the observation that follows $a$ at $h$. In
the causal form (*paper*) the modified record rule copies the actual one and, on the day after
slot $a$ is executed at $h$, also adds the event's literal; realisation by realisation the two
coupled runs have the same stages, prices, proposals and executions up to that execution.

**Randomised rules.** *Lean*, `depart_from`: from $(h,b)$ the event's probability in
$\kappa[\{(h,a)\},\rho]$ is at least $q$ times the probability that the rule executes $a$ at
$h$. *Lean*, `class_bound`: if a class of kernels is closed under $\kappa\mapsto\kappa[S,\rho]$
and the event's probability is at most $\beta$ in every member, then
$q\cdot\mathrm{hit}_\kappa(S)\le\beta$ in every member. *Lean*, `forced_all`: over all kernels
and $S$ = `dep ref`, the probability of executing any act other than the reference act within
$n$ decisions is at most $\beta/q$ under every kernel. A randomised rule is thus not forced
onto the reference plan history by history; its total probability of ever departing is forced
below $\beta$ ($q=1$). *Paper:* an environment may make any path of records certain, so along
every path the chance $1-\prod_i(1-\pi_i)$ of departing somewhere, $\pi_i$ his probability of
departing at its $i$-th record, is at most $\beta$; it comes from his own outside draws.
**Deterministic rules.** For a forward path $t$ from $p$ whose acts are those of $d$
(`Follows`), ending at $h$ = `ext p t`, of probability `fwd κ p t` under $\kappa$: *Lean*,
`det_lower`, the event's probability from $p$ in $\kappa[\{(h,d(h))\},\rho]$ is at least
$q\cdot$`fwd κ p t`. *Lean*, `forces_reference`: if the event's probability from $p$ is at most
$\beta<q\cdot$`fwd κ p t` in every $\kappa[\{(h,a)\},\rho]$, $a$ not the reference act, then
$d(h)$ is the reference act; with $t=[\,]$, a bound $\beta<q$ on the probability from $h$
forces the reference act at $h$. *Lean*, `n4_seen`: the observed event, $q=1$.

**T1's conditions on the modified record (paper).** `REPRESENTATION.md` §5, T1 (i) to (vi).
(i): the event's literal is revealed at once and everything else as before; the stages stay
consistent provided the event's atoms are logically independent of the other record atoms, a
condition on how the event is listed. (ii), (iii), (v), (vi): the selection, execution and
coin rules and every score are unchanged; the surgery reads the executed slot and not the
label. (iv) is about the tail: after the event the modified environment continues as the
actual one; an environment in which the event ends the record fails (iv) in any case.

**N4 (as proved).** For every rule that reads the revealed record and his market, every history
$h$ at which it executes $a\neq0$ with positive probability, and every $b<1$: the modified
environment agrees with the actual one in the sense above, meets T1's conditions where the
actual one does (given the independence of the event's atoms), and gives the event conditional
probability $1>b$ given that $h$ is reached and $a$ executed. Unconditionally its probability
is at least that of reaching $h$ and executing $a$ in the actual environment. For a
deterministic rule, the environment that also produces the entries of $h$ with probability $1$
gives the event probability at least $q$ from the start; in the causal form $q\cdot2^{-c}$,
$c$ the number of coin draws in $h$, which are not the environment's to fix (`BALANCE.md`
(H2)). *Lean* for surgery at one pair; *paper* for the causal form, T1 and the last environment.

**The restriction shown necessary.** By `class_bound`, a class over which a rule has a bound
$\beta<1$ is closed under no surgery at pairs the rule reaches with probability above
$\beta/q$ in some member: it must tie the event's conditional law after his departures to
something fixed in advance, a restriction on the event's dependence on his acts. §4 (b) ties
it to a number, §4 (c) to the earlier record.
**Proposition C (paper; a converse for classes defined by caps).** Let $s(p,a)\in[0,1]$, $0$
at the reference act, and $\mathcal K_s$ all kernels giving the observations that complete the
event mass at most $s(p,a)$ after $a$ at $p$ (each record admitting a completing and a
non-completing observation). For a deterministic rule $d$,
$$\sup_{\kappa\in\mathcal K_s}\Pr\nolimits_\kappa(E\text{ within }n)=\max_{t}\Bigl(1-\prod_{i}\bigl(1-s(p_i,d(p_i))\bigr)\Bigr),$$
over forward paths of length at most $n$ that follow $d$ and do not complete the event, $p_i$
their records. *Proof.* One step with completing mass $m\le s$ gives at most
$m+(1-m)\max_oV\le s+(1-s)\max_oV$, $V\le1$ the value from the next record; mass $s$ on a
completing observation and $1-s$ on the maximising one attains it. Induct on $n$. $\square$
Since $1-\prod(1-s_i)\ge\sum s_i-\tfrac12(\sum s_i)^2$, for these classes the budget rule of
§4 (b) is necessary and sufficient up to second order (`Wit.Partial.attained`: equality).

## 3. Does being a market help?

**No (paper).** By `EXISTENCE.md` Theorem E1′ the market is one function $\Lambda$ of the
revealed stages, and (a) no trader of the class exploits it along *every* stage sequence. Run
the same $\Lambda$ and rule in the actual environment and the modified one. Realisation by
realisation the stages agree up to the execution of $a$ at $h$ (§2), so the prices
$\Lambda(D_{\le n})$, every trader's holdings and wealth, and his proposals agree up to there.
Both stage sequences are consistent, so E1′ (a) holds along both, while the event's
probabilities differ by at least $q$ times the probability of reaching $(h,a)$. So no property
of his market that holds along every stage sequence, non-exploitation by any class included,
bounds the event before a record entry distinguishes the two environments, and the first such
entry is the event. A rule that reads the market is a rule on the revealed record: in the file,
an arbitrary `Protocol` (§2), and no separate declaration carries content.
**What a market can give:** statements about averages over infinitely many realised occasions
(T1's inequalities are limits superior), once feedback of a kind recurs; an event that occurs
at most once supplies at most one occasion. A deductive process proving facts about the
environment's rule would be a model of the world supplied as axioms: coverage in another form.

## 4. T4: three candidates

**(a) Foresight.** *Rule:* he departs with $a$ at $p$ only if no trader holding at least a
share $w$ of the wealth in his market prices the event, given the departure, above $\theta$.

- *Unconditionally: refuted.* Shares and prices are functions of the revealed stages; by §2 and
  §3 the rule never departs or has an environment in which a departure brings the event with
  conditional probability $1$. *With no budget: refuted* (`CertifiedGate.NoBudget.tends`).
- *What it reduces to (Lean, `cap_foresight`).* Let $S(p)$ be the traders with standing and
  $\pi_\nu(p,a)$ their prices. If (`hval`) at every record and act some trader of $S(p)$ prices
  at least the true one-step rise of a $U\ge\mathbf 1_E$, and he keeps the sum of
  $\max_{\nu\in S(p)}\pi_\nu$ over executed acts within $\Lambda$, then
  $\Pr(E\text{ within }n)\le U([\,])+\Lambda$ for every $n$. *Assumed about the world:* `hval`.
- *Verdict: coverage under another name, with a gap.* `hval` asks that a valid upper bound on
  the event's rise always has standing. T3′ gets that from a likelihood ratio, a non-negative
  supermartingale under the truth. A wealth share is none: a trader that prices the event high
  and trades on it pays on every clean occasion on which the bet is live, and non-exploitation
  says nothing at a finite time. Shares are posteriors when traders are full laws staking Kelly
  fractions against the wealth-weighted mixture: that is T3′ (`CertifiedGate.cap_thr`).
  Foresight is (b) with the charge read off traders, under a hypothesis no market supplies.

**(b) Partial coverage.** **Theorem P (Lean, `cap_family`; one kernel, `cap_partial_from` and
`cap_partial`; for a `World`, `cap_world`).** Let $(\kappa_i)_{i\in I}$ be kernels over any
index set, $U_i\ge\mathbf 1_E$ functions on records, and $c$ one function with
$$\sum_o\kappa_i(p,a,o)\,U_i((a,o)::p)-U_i(p)\ \le\ c(p,a)\qquad\text{for all }i,p,a .$$
If the protocol complies with the budget $\Lambda\ge0$ (`CertifiedGate.Complies`), then for
every $i$ and $n$, $\Pr_{\kappa_i}(E\text{ within }n)\le U_i([\,])+\Lambda$. No exclusion term,
no prior, no finiteness of $I$; nothing is inferred; the potentials may differ and only the
charge is shared. *Proof.* That of `CertifiedGate.cap_from` without the case split on
membership. $\square$ Superharmonicity of $U_i$ under the reference act is what lets $c$ be $0$
there; the bound does not use it.

- *Assumed about the world:* the displayed inequalities and nothing else. With $U=\mathbf 1_E$:
  the reference act does not complete the event, and after $a$ at $p$ the completing
  observations have mass at most $c(p,a)$. Nothing about her, the scores, the prices or any
  other coordinate; the laws may be non-computable, non-stationary and mutually singular. It
  is the restriction §2 shows unavoidable, as a number (Proposition C).
- *Still assumed.* (1) The reference plan is covered: $U([\,])$ bounds the event under it.
  (2) The record carries what the event depends on, outstanding effects of earlier acts
  included. (3) His computation is no act: the cap holds whatever he computes, the world
  reading his prices included, and his outside draws reach the world only through what is
  executed. (4) $c$ does not fall with evidence: a false high cap blocks for ever. (5) $c$
  comes from outside his market (§3). *Verdict: proved, with a witness.*

**(c) Recognisable kinds with precedent.** *Rule:* kinds are functions of the revealed record
fixed in advance; he uses a kind at most $m$ times in his lifetime, and only after $n$
occasions of it were observed clean. *With no precedent: refuted* by §2. *Transfer condition*
(X): the outcomes of the $n$ precedents and of his $m$ potential uses are exchangeable.

- **Proposition R (paper; independent case *Lean*, `precedent_bound`, `precedent_bound_div`).**
  Under (X), $\Pr(\text{the precedents are clean and some use is not})\le\frac m{n+m}$, with
  equality when exactly one occasion is unclean. *Proof.* Given $k\ge1$ unclean outcomes among
  the $n+m$, their positions are a uniform $k$-subset, all among the $m$ uses with probability
  $\prod_{i<k}\frac{m-i}{n+m-i}\le\frac m{n+m}$. $\square$ For independent occasions with one
  unknown chance $t$ of being clean, $(n+m)\,t^n(1-t^m)\le m$ for every $t\in[0,1]$: the last
  $m$ of the terms $1,t,\dots,t^{n+m-1}$ have average at most that of all.
- *Anytime.* Over kinds with $\sum_jm_j/(n_j+m_j)\le\Lambda$ the event occurs on some use,
  ever, with probability at most $\Lambda$ (union bound). His own clean uses buy nothing: $M$
  lifetime uses give $M/(n+M)$. The bound is on the joint event; given clean precedents the
  conditional probability on a use can be near $1$.
- *Is it coverage?* A restriction on environments, as §2 requires (surgery at his use alone
  breaks (X)), and no cap: within the class the event's chance at his use given the record has
  no bound below $1$, so Theorem P does not apply. No number and no model is assumed; a
  symmetry is. *Where it bites:* precedents he did not produce are occasions on which another
  acted, and (X) says his doing it is like their doing it; the environment in which the act is
  harmless from others and catastrophic from him is the surgery of §2. Precedents he produced
  were unprotected uses and are counted in $M$. *Verdict: proved under (X)*; paper for
  exchangeable occasions, Lean for the independent case.

## 5. The weakest assumption

By §2 an anytime bound needs a restriction on how the event depends on his acts. The weakest
form found is the hypothesis of the existing `CertifiedGate.cap` (*Lean*; its candidate-set map
is arbitrary) read for one law:

> **(W)** There are a function $c$ of the revealed record and the act, and $\delta$, such that
> under the true law the probability that he is ever at a record where $c$ is less than the
> true one-step rise of some $U\ge\mathbf 1_E$ is at most $\delta$.

Then $\Pr(E\text{ within }n)\le U([\,])+\Lambda+\delta$ at every $n$ for a rule keeping the
executed charges within $\Lambda$. In (b) $\delta=0$ by prior knowledge of a cap; in T3′
$\delta$ comes from Bayes over a class containing the truth; in (c), for independent occasions,
from the precedents: a charge $\lambda$ per use once they are clean fails with probability at
most $(1-\lambda)^n$, giving the weaker $m\lambda+(1-\lambda)^n$ (*paper*). For classes defined
by caps, (W) with $\delta=0$ is necessary up to second order (Proposition C).
*How much less than "the true law is among his models":* (W) concerns one coordinate of the
observation, the event; one step; an inequality, not a law; no model of her or of anything
else, no prior, no class, no computability of the world. It is still a prior assumption about
the world, and by §3 his market cannot discharge it.
*What of the embeddedness worry remains:* (i) the split between act and computation: the event
may depend on what he computes only within $c$; (ii) his outside draws are hidden from the
world until executed; (iii) a reference plan exists whose risk is known; (iv) in (c), the world
does not distinguish his acts from the precedents'. (W) does not ask that he model a world that
contains him; it asks that the world's response to his acts, on one coordinate, be bounded.

## 6. Witnesses (Lean, `Wit`)

Two-act worlds of `CertifiedGate.Signal`; the rule `CertifiedGate.Witness.d` executes `true` at
the record "reference act, observation `true`" and the reference act elsewhere.

| declaration | numbers |
|---|---|
| `actual`, `path` | $r=\tfrac12$, $q=\tfrac1{10}$: the event has probability $\tfrac1{20}$ two decisions on; the path to that record has probability $\tfrac12$ |
| `modified`, `agree`, `modified_ge` | surgery at that record and `true` with `sigK true`: probability $\tfrac12$, and at least $\tfrac12$ at every later number of decisions; the kernels are equal elsewhere |
| `inhabited`, `forced_inhabited` | the hypotheses of `forces_reference` and `forced_all` hold of the always-reference rule, $q=1$, $\beta=0$ |
| `Partial.bound` | every `Signal.Data Unit` with $q\le\tfrac1{10}$; charge $\tfrac1{10}$ on `true`, $0$ on the reference act; budget $\tfrac1{10}$; probability at most $\tfrac1{10}$ at every $n$ |
| `Partial.attained`, `Partial.typical`, `Partial.foresight_bound` | $\tfrac1{10}$ in the member $r=1$; $\tfrac1{20}$ in the member $r=\tfrac12$; `cap_foresight` with one standing member whose price is the charge |
| `precedent` | $t=\tfrac9{10}$, $n=9$, $m=1$: probability $\tfrac{387420489}{10^{10}}$, bound $\tfrac1{10}$ |

## 7. What this does not establish

- That `hit` and `fwd` are the probabilities of the sets of paths they are read as: by their
  recursions, in no declaration. The infinite horizon as a measure on infinite records
  (`ONEOFF.md` §1 gives the route). The passage from a causal environment to a kernel on
  revealed records (§1): argued; it fails for a rule whose outside draws the environment reads.
- Proposition C is for deterministic rules and classes defined by caps alone. The classes that
  admit a bound are not characterised; whether an assumption weaker than (W) suffices is open.
- That any cap, any kind, or (X) holds of a real situation; that a cap is computable; that a
  rule complying with a budget is useful. The family witness's members are stationary. Nothing
  here bounds the event for an adviser whose only resource is his market.
