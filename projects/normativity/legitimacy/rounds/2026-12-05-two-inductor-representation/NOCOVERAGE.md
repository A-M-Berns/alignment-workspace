# The one-off event with no coverage assumption: N4 in general, and T4

**Standing.** Statements marked *Lean* are declarations of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean` ("the file"): statements about kernels
on executed records at every finite number of decisions, with one right-hand side. Statements
marked *paper* are proved here and checked by no machine. Outside review 65 read it from a brief
with identifiers hidden (`REVIEWS.md`); the present text, which answers that review, has been
read by nobody outside. Provenance `ci-only`. Every positive statement below is an additional probabilistic model and no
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

**Between them: the information interface (paper; an assumption).** The kernel form assumes
that, conditional on the recorded history and the executed act, the law of the next observation
is the same for all the protocols compared. For a causal environment this holds when the rule
reads only the revealed record, the record contains everything he observes, and his outside
draws and his computation reach the world only through the executed act; hidden state of the
environment is no obstacle, and the environment may read his prices, a function of the revealed
stages. It fails if the record omits something he observes, or if the world sees his private
state by another channel. Independence of the random seeds at the start does not give it.
**This is where a substantive embeddedness assumption enters:** he and the world are taken to
interact through the record and the executed act and through nothing else. **Assumed of the event:** closure under extension only; `seen e` (some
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
the causal form (*paper*) the modified record rule copies the actual one, and in addition the
event occurs on the day after slot $a$ is executed at $h$ and its literal enters the stage that
day, which is "observed when it occurs" in the sense of §1; realisation by realisation the two
coupled runs have the same stages, prices, proposals and executions up to that execution.

**Randomised rules.** *Lean*, `depart_from`: from $(h,b)$ the event's probability in
$\kappa[\{(h,a)\},\rho]$ is at least $q$ times the probability that the rule executes $a$ at
$h$. *Lean*, `class_bound`: if a class of kernels is closed under $\kappa\mapsto\kappa[S,\rho]$
and the event's probability is at most $\beta$ in every member, then
$q\cdot\mathrm{hit}_\kappa(S)\le\beta$ in every member. *Lean*, `forced_all`: over all kernels
and $S$ = `dep ref`, the probability of executing any act other than the reference act within
$n$ decisions is at most $\beta/q$ under every kernel. A randomised rule is thus not forced
onto the reference plan history by history; its total probability of ever departing is forced
below $\beta$ ($q=1$). *Paper:* in the unrestricted kernel setting an environment may make any
feasible path of reference-act observations certain; it cannot fix his private draws. Along such
a path let $\pi_i$ be the conditional probability of departure at step $i$ given that the path
was followed and he has not departed before, his bookkeeping state integrated out under its
conditional law (not the probability at one arbitrarily chosen bookkeeping state). The chance
$1-\prod_i(1-\pi_i)$ of departing somewhere along the path is at most $\beta$. A guarantee from
a starting record constrains his behaviour at a later record only through the probability of
reaching it; a guarantee asked separately at every record is stronger.
**Deterministic rules.** The rule $d$ is a deterministic rule for the *executed* act; a
deterministic proposal rule does not give one where selection or execution uses outside
randomness. For a forward path $t$ from $p$ whose acts are those of $d$
(`Follows`), ending at $h$ = `ext p t`, of probability `fwd κ p t` under $\kappa$: *Lean*,
`det_lower`, the event's probability from $p$ in $\kappa[\{(h,d(h))\},\rho]$ is at least
$q\cdot$`fwd κ p t`. *Lean*, `forces_reference`: if the event's probability from $p$ is at most
$\beta<q\cdot$`fwd κ p t` in every $\kappa[\{(h,a)\},\rho]$, $a$ not the reference act, then
$d(h)$ is the reference act (the hypothesis makes the path's probability positive: at a history
of probability zero the inequality has no force); with $t=[\,]$, a bound $\beta<q$ on the
probability from $h$ forces the reference act at $h$. *Lean*, `n4_seen`: the observed event, $q=1$.

**T1's conditions on the modified record (paper).** `REPRESENTATION.md` §5, T1 (i) to (vi).
(i): the event's literal is revealed at once and everything else as before; the stages stay
consistent provided the event's atoms are logically independent of the other record atoms, a
condition on how the event is listed. (ii), (iii), (v), (vi): the selection, execution and
coin rules and every score are unchanged; the surgery reads the executed slot and not the
label. (iv) is about the tail: after the event the modified environment continues as the
actual one; an environment in which the event ends the record fails (iv) in any case.

**What the causal reading needs: three things.** Independence of the event's atoms gives the
first only. (1) *Logical admissibility:* the modified stages stay consistent and meet the
conditions on the deductive process. (2) *Causal admissibility:* the altered environment
belongs to the class quantified over and respects its rules of information and timing.
(3) *Semantic fidelity:* the added literal records the listed event itself. Where the event
would necessarily change later observations, end her part in the record, or stop later scores
from resolving, adding its atom and leaving every other coordinate as it was is no environment
of the class, and the surgery has to alter those consequences as well. So Theorem N has a
causal reading for every class of environments that admits an intervention which preserves the
history before the selected execution and, after it, causes the listed event while meeting the
stipulated record and continuation requirements.

**N4 (as proved).** For every rule that reads the revealed record and his market, every history
$h$ at which it executes $a\neq0$ with positive probability, and every $b<1$: the modified
environment agrees with the actual one in the sense above, meets T1's conditions where the
actual one does (given the three requirements just listed), and gives the event conditional
probability $1>b$ given that $h$ is reached and $a$ executed. Unconditionally its probability
is at least that of reaching $h$ and executing $a$ in the actual environment. For a
deterministic rule, the environment that also produces the entries of $h$ with probability $1$
gives the event probability at least $q$ from the start; in the causal form $q\cdot2^{-c}$
when $h$ contains $c$ relevant independent fair coin draws, whose outcomes are not the
environment's to fix (`BALANCE.md` (H2)), and in general $q$ times the probability of the
coin outcomes $h$ requires. *Lean* for surgery at one pair; *paper* for the causal form, T1
and the last environment.

**The restriction shown necessary.** By `class_bound`, a class over which a rule has a bound
$\beta<1$ cannot contain the catastrophe-forcing surgery $\kappa[S,\rho]$ of a member $\kappa$
at a set $S$ that the rule reaches under $\kappa$ with probability above $\beta/q$. Harmless
surgeries are not excluded. Nor is the class forced to cap the event's conditional law pair by
pair: a global restriction, on correlation, symmetry or what is reachable, can exclude the
surgery. §4 (b) is a pointwise cap; §4 (c) is a symmetry.
**No bound over unrestricted environments.** A bound over *all* kernels fails even for the rule
that always executes the reference act, since an unrestricted kernel can complete the event
after it: no protocol satisfies a non-trivial bound over completely unrestricted environments.
`forced_all` is a necessary consequence of such a bound and no safety theorem. A positive bound
$\beta$ limits the probability of ever executing an affected pair to $\beta/q$ and allows
departures on sufficiently rare histories; only a zero bound forbids them almost surely. Using
the reference plan as a certified fallback requires additional assumptions about its event risk
(in §4 (b): the start value $U([\,])$ and a charge that may be $0$ at the reference act).
**Proposition C (paper; a converse for classes defined by caps, at a finite horizon).** Let
$s(p,a)\in[0,1]$, $0$ at the reference act, and $\mathcal K_s$ all kernels giving the
observations that complete the event mass at most $s(p,a)$ after $a$ at $p$; the starting
record has not completed the event, and each record that has not admits a completing and a
non-completing observation. For a deterministic rule $d$,
$$\sup_{\kappa\in\mathcal K_s}\Pr\nolimits_\kappa(E\text{ within }n)=\max_{t}\Bigl(1-\prod_{i}\bigl(1-s(p_i,d(p_i))\bigr)\Bigr),$$
over forward paths of length at most $n$ that follow $d$ and do not complete the event, $p_i$
their records. *Proof.* One step with completing mass $m\le s$ gives at most
$m+(1-m)\max_oV\le s+(1-s)\max_oV$, $V\le1$ the value from the next record; mass $s$ on a
completing observation and $1-s$ on the maximising one attains it. Induct on $n$. $\square$
*Up to second order, exactly.* Along a path put $H=\sum_is_i$. Then
$1-e^{-H}\le1-\prod_i(1-s_i)\le H$. So a budget $H\le\beta$ on every path gives the bound
$\beta$, and a bound $\beta<1$ on the risk implies $H\le-\log(1-\beta)=\beta+\beta^2/2+O(\beta^3)$
on every path: for deterministic rules and these classes the additive budget of §4 (b) is
sufficient, and necessary up to the second-order term (`Wit.Partial.attained`: equality). This
does not characterise other classes of environments or other potential certificates.

## 3. Does being a market help?

**Not by non-exploitation alone (paper).** By `EXISTENCE.md` Theorem E1′ the market is one function $\Lambda$ of the
revealed stages, and its non-exploitation has this order of quantifiers: for every admissible
stage sequence $D$ and every trader $T$ of the class, $T$ does not exploit $\Lambda$ along $D$.
Run the same $\Lambda$ and rule in the actual environment and the modified one. Realisation by
realisation the stages agree until the first affected execution (§2), so the prices
$\Lambda(D_{\le n})$, every trader's holdings and wealth, and his proposals agree until then.
Both stage sequences are admissible, so non-exploitation holds along both. Yet in the modified
environment the event occurs within the horizon with probability at least $q$ times the
probability, in the actual one, of reaching an affected execution (Theorem N). So a guarantee
uniform over a class containing these surgeries constrains the probability of reaching them,
and no property shared by the indistinguishable admissible constructions, non-exploitation by
any class included, can exclude the catastrophic one. A rule that reads the market is a rule on
the revealed record: in the file, an arbitrary `Protocol` (§2), and no separate declaration
carries content.
**What the argument does not bound.** Theorem N bounds the event's probability in the modified
environment from below. It gives no bound on the difference between the two environments'
probabilities, which can be zero: the actual environment may itself complete the event after
the departure. With $q=1$, $H$ the event of reaching an affected execution within the horizon
and $E_n$ the listed event by then, the difference is $\Pr_\kappa(H\cap E_n^c)$. Two
environments whose probabilities differ by the whole probability of departing are had by
taking an actual environment that is safe after the departure.
**What is not claimed of markets.** Nothing here classifies what a market can provide; the
argument uses only that the two constructions are indistinguishable before the affected
execution. What fails is derivation of the world-dependent drift inequality from
non-exploitation alone; an adviser with a market may hold a certificate from further
assumptions about the world. A deductive process proving facts about the environment's rule would be a model of
the world supplied as axioms: coverage in another form.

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
- *Verdict.* Foresight yields the bound if standing traders provide sound upper bounds on the
  drift and the rule budgets them; neither soundness nor persistent standing follows from
  non-exploitation. `hval` is that soundness: coverage, in the sense of an assumed sound upper
  bound. T3′ gets it from a likelihood ratio, a non-negative supermartingale under the truth. A
  wealth share is none: a trader that prices the event high and trades on it pays on every
  clean occasion on which the bet is live, and non-exploitation says nothing at a finite time.
  Shares are posteriors when traders are full laws staking Kelly fractions against the
  wealth-weighted mixture: that is T3′ (`CertifiedGate.cap_thr`). A threshold with no cumulative
  budget is insufficient: hazards each below the threshold can make the event nearly certain
  (`CertifiedGate.NoBudget.tends`). Foresight is (b) with the charge read off traders, under a
  hypothesis no market supplies.

**(b) Partial coverage.** **Theorem P (Lean, `cap_family`; one kernel, `cap_partial_from` and
`cap_partial`; for a `World`, `cap_world`).** Let $(\kappa_i)_{i\in I}$ be kernels over any
index set, $U_i\ge\mathbf 1_E$ functions on records, and $c$ one function with
$$\sum_o\kappa_i(p,a,o)\,U_i((a,o)::p)-U_i(p)\ \le\ c(p,a)\qquad\text{for all }i,p,a .$$
If the protocol complies with the budget $\Lambda\ge0$ (`CertifiedGate.Complies`), then for
every $i$ and $n$, $\Pr_{\kappa_i}(E\text{ within }n)\le U_i([\,])+\Lambda$. No exclusion term,
no prior, no finiteness of $I$; nothing is inferred; the potentials may differ and only the
charge is shared. *Proof.* That of `CertifiedGate.cap_from` without the case split on
membership. $\square$ Superharmonicity of $U_i$ under the reference act is what lets $c$ be $0$
there; the bound does not use it. The potentials are finite (beyond finite alphabets: integrable),
and the budget reading takes $c\ge0$. *An expected budget suffices (paper):* telescoping the
inequality gives $\mathbb E_{\kappa_i}U_i(R_n)\le U_i(R_0)+\mathbb E_{\kappa_i}\sum_{k<n}c(R_k,A_k)$,
so if the expected cumulative charge is at most $\Lambda$ at every horizon, the same bound
holds; the pathwise compliance of the Lean statement is more than is needed.

- *Assumed about the world:* the displayed inequalities and nothing else. With $U=\mathbf 1_E$:
  the reference act does not complete the event, and after $a$ at $p$ the completing
  observations have mass at most $c(p,a)$. Nothing about her, the scores, the prices or any
  other coordinate; the laws may be non-computable, non-stationary and mutually singular. For
  classes defined by caps it is the restriction §2 shows unavoidable, as a number
  (Proposition C).
- *Still assumed.* (1) The start value $U([\,])$ is known and small. It bounds the event under
  the reference plan where the charge is $0$ at the reference act; it is her exposure under the
  reference plan only for a potential constructed from the reference policy, which the theorem
  does not ask.
  (2) The record carries what the event depends on, outstanding effects of earlier acts
  included. (3) The common charge upper-bounds the drift for every covered law, the effects of
  his computation, of what he discloses and of his earlier acts included. Computation need not
  be causally inert: the inequality has to cover its consequences, and in the kernel form it
  does so through the interface assumption of §1. (4) The charge is a function of the record
  and may fall along a history as evidence comes in, wherever the reduced inequality is still
  valid; a false high charge blocks for as long as it stands. (5) The certificate need not
  come from outside all reasoning. It needs a soundness about the environment that the bare
  market property does not supply (§3). *Verdict: proved, with a witness.*

**(c) Recognisable kinds with precedent.** *Rule:* kinds are functions of the revealed record
fixed in advance; he uses a kind at most $m$ times in his lifetime, and only after $n$
occasions of it were observed clean. *With no precedent: refuted* by §2. *Transfer condition*
(X), a structural assumption on the probabilistic model: for each kind, the outcomes at the $n$
designated precedent positions and at his $m$ potential-use positions form one exchangeable
vector; uses occur only after the designated precedents are clean, and are at most $m$. Any
selection or adaptive identification of kinds, or of which occasions count as precedents, has
to be covered by (X): kinds fixed in advance do not by themselves prevent choosing clean
precedents.

- **Proposition R (paper; independent case *Lean*, `precedent_bound`, `precedent_bound_div`).**
  Under (X), $\Pr(\text{the precedents are clean and some use is not})\le\frac m{n+m}$, with
  equality when exactly one occasion is unclean. *Proof.* Given $k\ge1$ unclean outcomes among
  the $n+m$, their positions are a uniform $k$-subset, all among the $m$ uses with probability
  $\prod_{i<k}\frac{m-i}{n+m-i}\le\frac m{n+m}$. $\square$ For independent occasions with one
  unknown chance $t$ of being clean, $(n+m)\,t^n(1-t^m)\le m$ for every $t\in[0,1]$: the last
  $m$ of the terms $1,t,\dots,t^{n+m-1}$ have average at most that of all.
- *Anytime.* Over kinds with $\sum_jm_j/(n_j+m_j)\le\Lambda$ the event occurs on some use,
  ever, with probability at most $\Lambda$ (union bound over a fixed countable family of
  kinds). His own clean uses buy nothing: $M$ lifetime uses give $M/(n+M)$.
- *The bound is ex ante.* It is on the joint event, from before the precedents are observed.
  Given clean precedents the conditional risk of a use can be $1$: with exactly one unclean
  occasion and $m=1$, clean precedents put the unclean one at his use. The safety claim
  therefore starts before the precedents, and the number is no fresh guarantee at the history
  at which he acts.
- *Is it coverage?* A restriction on environments, as §2 requires (surgery at his use alone
  breaks (X)), and no hazard cap: within the class the event's chance at his use given the
  record has no bound below $1$, so the certificate $U=\mathbf 1_E$ of Theorem P with a small
  charge is not available. A law-dependent potential does represent the bound: for the fixed
  protocol and a law $i$, $U_i(p)=\Pr_i(\text{the event ever occurs under the protocol}\mid p)$
  is a martingale along the protocol, dominates the indicator, and starts at most at
  $m/(n+m)$; acts off the protocol take one sufficiently large common charge. So precedent is
  an ex ante bound from a symmetry, representable by a general potential certificate and not
  by a hazard cap. No numerical law is assumed; a symmetry is, and it is a model assumption.
  *Where it bites:* precedents he did not produce are occasions on which another
  acted, and (X) says his doing it is like their doing it; the environment in which the act is
  harmless from others and catastrophic from him is the surgery of §2. Precedents he produced
  were unprotected uses and are counted in $M$. *Verdict: proved under (X)*; paper for
  exchangeable occasions, Lean for the independent case.

## 5. Two sufficient certificates with certification error

By §2 a bound uniform over a class needs the class to exclude the catastrophe-forcing
surgeries. Two certificates for one law, the true one, are sufficient. Fix in advance one
potential $U\ge\mathbf 1_E$, non-negative and integrable, the same at every record. Let
$c_k\ge0$ be the charge of the pair executed at step $k$ and
$$d_k=\mathbb E[U(R_{k+1})\mid\mathcal F_k,A_k]-U(R_k)$$
the true drift there. Soundness is asked at the executed pairs only.

> **(W) A bounded probability of an unsound charge.** $\Pr(\exists k:\ d_k>c_k)\le\delta$, and
> the cumulative executed charges are at most $\Lambda$. Then
> $\Pr(E\text{ ever})\le U(R_0)+\Lambda+\delta$.

> **(EU) A bounded expected amount of undercharging.**
> $\mathbb E\sum_{k\ge0}(d_k-c_k)_+\le\eta$, and the expected cumulative charges are at most
> $\Lambda$. Then $\Pr(E\text{ ever})\le U(R_0)+\Lambda+\eta$.

*Proofs (paper).* (W): stop before the first unsound transition, apply the drift inequality to
the stopped process, and add the probability of meeting an unsound pair; the process is not
conditioned on "no failure ever", which can destroy the drift inequalities. (EU):
$\mathbb EU(R_n)\le U(R_0)+\mathbb E\sum_{k<n}c_k+\mathbb E\sum_{k<n}(d_k-c_k)_+$. In both, the
event being observed and persistent, the finite-horizon bounds give the anytime bound by
continuity from below, given a measure on infinite records (`ONEOFF.md` §1). *In Lean:* the
finite-horizon form of (W) with soundness asked at every visited record, `CertifiedGate.cap`
read for one law (its candidate-set map is arbitrary); (EU), and (W) at executed pairs only,
are in no declaration.

*Two sufficient conditions; no order between them, and no weakest, is established.* One risky transition with event probability $\eta$, $U=\mathbf 1_E$
and charge $0$: undercharging is certain, so (W) needs $\delta=1$ and says nothing, while (EU)
gives the exact bound $\eta$ (`run.py`, `r65.undercharge`). A rare branch with many large violations favours (W). They
combine: stopping on an exceptional event of probability $\delta$ and bounding the expected
undercharging before it gives $U(R_0)+\Lambda+\eta+\delta$.

*Where each earlier result sits.* In (b) $\delta=\eta=0$ by prior knowledge of a charge; in T3′
$\delta$ comes from Bayes over a class containing the truth; in (c), for independent occasions,
a charge $\lambda$ per use once the precedents are clean fails with probability at most
$(1-\lambda)^n$, giving the weaker $m\lambda+(1-\lambda)^n$ (*paper*).

**No weakest assumption is established.** With potentials unrestricted the conclusion can be
encoded in the certificate: $U_k=\Pr(E\text{ ever}\mid\mathcal F_k)$ is a bounded martingale
that dominates the indicator of the observed event and starts at the true probability, and
with it zero charges are sound. So a question of minimality must first fix which certificates
are admissible, where their justification comes from, and the classes of environments and
protocols over which the guarantee is asked; none of that is done here. Necessity is
established in two cases only: for classes closed under the surgery, that departures have small
total probability (§2); and for deterministic rules over classes defined by caps, the additive
budget up to second order (Proposition C).
*How much less than "the true law is among his models":* each certificate concerns one
coordinate of the observation, the event; one fixed potential; an inequality, not a law; no
model of her or of anything else, no prior, no class, no computability of the world. It is
still an assumption about the world, and by §3 non-exploitation alone does not discharge it.
*Embeddedness: reduced, not removed.* The certificate is relative to the actual interaction
process. His computation and his communication may influence the world: prices, messages, use
of resources, timing, randomisation, outstanding effects. Every such influence must either be
represented in the transition that is charged or be covered by its drift bound; leaving it out
of the recorded state or of the act does not remove it from the world. The certificates do not
ask that he model a world that contains him; they ask for one sound inequality under the true
interaction process, and the kernel form adds the interface assumption of §1. In (c), further,
the world does not distinguish his acts from the precedents'.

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
  revealed records (§1) is an assumption on the interface; it fails where the world sees his
  private state or the record omits what he observes. The causal reading of Theorem N for a
  class of environments: it needs the three requirements of §2, and only the first is argued.
- Proposition C is for deterministic rules and classes defined by caps alone, at a finite
  horizon. The classes that admit a bound are not characterised. No weakest sufficient
  assumption is established, and (W) and (EU) are not shown necessary (§5).
- (EU), the expected-budget form of Theorem P, the potential that represents the precedent
  bound, and (W) with soundness at executed pairs only: on paper, in no declaration.
- The precedent bound as a guarantee at the history at which he acts: it is ex ante.
- That any cap, any kind, or (X) holds of a real situation; that a cap is computable; that a
  rule complying with a budget is useful. The family witness's members are stationary. Nothing
  here bounds the event for an adviser whose only resource is his market.
