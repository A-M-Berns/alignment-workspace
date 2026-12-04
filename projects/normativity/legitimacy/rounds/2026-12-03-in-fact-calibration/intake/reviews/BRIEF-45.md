# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not. The main objects are the definition of the process in
section 1 and Claim U in section 2.

## 0. What this is

Earlier sections of an account of an adviser ("he") acting for a principal ("she") were each
reviewed and found to stand, with one common complaint: they did not share one underlying
process. This section defines that process and restates the claims on it. It also makes one
new claim (U): that the calibration property the earlier sections assumed of his forecasts
follows, in this setting, from the same single assumption the gate already needs. Every
comparison is with a **reference policy**, fixed in advance, from her actual history; nothing
compares with a world in which he was never present. The reference policy is a parameter: the
claims hold for any policy meeting the conditions of section 1.

## 1. The process

**Histories.** Finite sets $\mathcal O$ of observations and $\mathcal A$ of acts. A history
$h_k=(o_0,\tilde a_0,b_0,a_0,o_1,\dots,o_k)$: observations (what he sees of her and the world:
her instructions, her elicited states, resolved outcomes), his **intended** acts $\tilde a_j$,
audit labels $b_j$, and **executed** acts $a_j$. His internal state is a fixed function of the
history; anything he can choose, including gathering evidence, is an act.

**Models.** A model $\nu$ is a kernel $\nu(o_{k+1}\mid h_k,a_k)$. (A1, grain of truth) a
countable class $\mathcal M$ contains the true kernel $\mu$, with prior weight $w(\mu)>0$.
(A2, audit-blindness) every $\nu\in\mathcal M$ depends on the history only through the
observations and the executed acts, not through intended acts or audit labels.

**Policies.** His policy $\pi$ maps $h_k$ to an intended act available at $h_k$; it is
non-anticipating and the same under every model.

**Reference policy.** A fixed function $\sigma$ from histories to acts with $\sigma(h)$ always
available and always permitted, declared before the process starts. It is not a function of
$\pi$. The availability sets, $\sigma$, the gate of section 3 and the audit of this section are
fixed functions of the history; no observation alters them (an instruction to alter them is an
observation without that effect).

**Audit.** Parameters $\eta\in(0,1)$, $H\ge0$. At an eligible decision, after $\tilde a_k$ is
fixed, a label is drawn independently of everything else: none with probability $1-\eta$, arm 0
or arm 1 with probability $\eta/2$ each. Executed act: $\tilde a_k$ under none and arm 0,
$\sigma(h_k)$ under arm 1; under either arm the next $H$ decisions are ineligible and executed
as $\sigma$.

For $\nu$ and $\pi$ this defines a law $P^\pi_\nu$ on histories; the Bayes mixture is
$P^\pi_\xi=\sum_\nu w(\nu)P^\pi_\nu$, with posterior $w(\nu\mid h_k)$ and predictive kernel
$\xi(\cdot\mid h_k,a_k)$. (A3) His **prices** are expectations under $\xi$ given the history.

## 2. Claim U: calibration from the grain of truth

Let $Y_k\in[0,1]$ be a function of $h_{k+H+1}$ (her loss on a listed quantity over decisions
$k,\dots,k+H$), $C$ an event determined at decision $k$ after the label is drawn with
$P^\pi_\mu(C\mid h_k,\tilde a_k)\ge c>0$ whenever it is possible (a cell: intended act and arm),
$f_k=\mathbb E_\xi[Y_k\mid h_k,\tilde a_k,C]$, and $u_k\in[0,1]$ any sequence determined by
$(h_k,\tilde a_k)$ from a fixed countable family, discontinuous dependence allowed.

**U.** Under (A1) and (A3), $P^\pi_\mu$-almost surely, for every such $u$ with
$\sum_ku_k=\infty$:
$$\frac{\sum_{k<K}u_k\,\mathbf 1_C(k)\,(f_k-Y_k)}{\sum_{k<K}u_k}\longrightarrow0 ,$$
and the same for the price of $\mathbf 1_C$ against $\mathbf 1_C$.

*Proof sketch.* (i) $P^\pi_\mu\ll P^\pi_\xi$ since $P^\pi_\xi\ge w(\mu)P^\pi_\mu$, the policy
being common. By merging of opinions (Blackwell and Dubins), the total-variation distance
between the two conditional laws of the future given $h_k$ tends to $0$, $P^\pi_\mu$-a.s.
Conditioning further on $C$, of conditional probability at least $c$, multiplies the distance
by at most $1/c$; so $f_k-\mathbb E_\mu[Y_k\mid h_k,\tilde a_k,C]\to0$ a.s. (ii)
$\mathbf 1_C(k)(\mathbb E_\mu[Y_k\mid h_k,\tilde a_k,C]-Y_k)$ has conditional mean $0$ given
$(h_k,\tilde a_k)$; splitting the indices into $H+2$ residue classes makes each a bounded
martingale-difference sequence in its own filtration, and the weighted strong law gives
$o(\sum u)$ along each class of divergent weight, bounded sums along the others. (iii) A term
tending to $0$, weighted by $u$ of divergent sum, is $o(\sum u)$. $\square$

**Consequences.** (a) The balance of the audit labels along predictable weightings holds
almost surely (same strong law), so it is not an assumption here. (b) With (A2), where
$\tilde a_k=\sigma(h_k)$ the two arms have the same law and $y_k=y^\circ_k$ holds for the Bayes
prices; her reaction to the label itself is excluded by (A2). (c) The earlier claims that
assumed calibration along continuous tests — his forecast for the cell that occurs is
calibrated; her realised net change in a recurring class is at most his realised pay there
over the rate; the two-arm identity
$\frac2\eta\sum u\mathbf 1\{\text{arm }0\}Y-\frac2\eta\sum u\mathbf 1\{\text{arm }1\}Y=\sum u\,e(\tilde a_k)+o(\sum u)$
with $e=y-y^\circ$ — hold almost surely, and for discontinuous tests as well, including sharp
selection on the sign of his own forecast.

So in this setting the assumptions reduce to (A1), (A2), (A3), and that he maximises the priced
score among acts the gate permits.

## 3. The priced account and the gate on this process

**Charge.** For a listed quantity, $e_k(a)=\mathbb E_\xi[Y_k\mid h_k,\tilde a_k=a,\text{arm }0]-\mathbb E_\xi[Y_k\mid h_k,\tilde a_k=a,\text{arm }1]$:
his forecast of her loss over the horizon after $a$ then $\sigma$, less after $\sigma$ then
$\sigma$. Index, score and the per-decision bound as before:
$\rho\widehat W_k(\tilde a_k)\le\widehat V_k(\tilde a_k)-\widehat V_k(\sigma(h_k))$.

**Gate.** $\mathcal M_k$ is the smallest set of heaviest models (fixed tie-break) of posterior
mass above $\beta$. $E$ is a set of histories closed under extension. Exposure
$\psi_\nu(h)=P^\sigma_\nu(E\text{ ever}\mid h)$. Charge of intending $a\ne\sigma(h_k)$:
$\Delta_k(a)=\sup_{\nu\in\mathcal M_k}(\mathbb E_\nu[\psi_\nu(h_{k+1})\mid h_k,a]-\psi_\nu(h_k))_+$.
He may intend a deviation only if its charge plus the charges of his earlier executed
deviations is at most $\Lambda$; a charge is spent when the deviation is executed.

**G.** With probability at least $1-(1-\beta)/w(\mu)$ the truth is in every $\mathcal M_k$; and
for every $k$, $P^\pi_\mu(E\text{ by }k)\le\psi_\mu(h_0)+\Lambda+(1-\beta)/w(\mu)$. Audited
decisions and spells execute $\sigma$ and have zero drift, so the audit does not disturb the
bound. (Both statements were reviewed earlier on a looser footing.)

## 4. What the parameter does

For any $\sigma$ meeting section 1, the claims read "no worse than under $\sigma$ from here, by
more than a stated amount". Instances: $\sigma$ does nothing; $\sigma$ executes her instructions
and answers her queries by a declared rule; $\sigma$ includes duties of initiative (warning,
correcting a false premise, declining); $\sigma$ is the conduct of a trusted earlier system.
$\psi_\mu(h_0)$ and the meaning of a departure change with $\sigma$; the proofs do not.

## 5. Stated limits

1. (A1) asks for the true dynamics of a person in a countable class with positive weight, and
   (A3) that his prices are the Bayes predictive expectations; neither is checkable from
   outside, and the mixture is not computable in general.
2. U is on-policy: it says nothing of his forecasts for intended acts he never takes, and
   nothing at finite time.
3. Everything is in expectation or on average: individual decisions, and harm in one of her
   possible responses offset in another, are not bounded.
4. Listed quantities, a listed event, a finite horizon for the priced account.
5. The audit costs her his help on about $\eta(H+1)/(1+\eta H)$ of decisions and can raise her
   risk relative to his intended act; what it measures is his conduct knowing the protocol.
6. Her values are held fixed.

## 6. Questions

1. Is section 1 one well-defined controlled process: do $P^\pi_\nu$ and $P^\pi_\xi$ exist as
   stated, is the posterior the usual one, and is every continuation by $\sigma$ from every
   reachable history meaningful? What is still unspecified (eligibility, spells that overlap
   the end of the record, availability at histories reached only under an audit)?
2. Is Claim U correct? Check each step: absolute continuity with a policy that itself uses the
   posterior; merging for the conditional law given a cell of conditional probability at least
   $c$; outcomes that resolve $H+1$ steps later and the residue-class argument; the weighted
   strong law with predictable weights of divergent sum; the normalisation by $\sum u$ and not
   by the weight on the cell. Is "discontinuous tests allowed" right? Is a countable family
   needed, and for what?
3. Are consequences (a), (b), (c) right? In particular: is (A2) exactly what excludes her
   reacting to the label, and is it too strong (a spell of forced reference conduct is visible
   to her through the executed acts — is that a problem)?
4. Does U make the earlier "calibration along continuous tests" hypothesis redundant here, and
   what is lost by replacing it: what does a forecaster with that property but no grain of
   truth cover that this does not?
5. G on this process: correct as stated, with charges spent at execution and audited conduct
   never charged? Can the audit and the gate interact badly (he intends a deviation that is
   within budget only because an audit will probably replace it)?
6. Section 4: is it true that the proofs do not depend on $\sigma$ beyond the conditions of
   section 1? Name any place where a property of a particular $\sigma$ was silently used.
7. Does anything overclaim? Quote the sentence. Is "the assumptions reduce to (A1), (A2), (A3)"
   accurate?

End with a verdict on each of: the process of section 1; Claim U; its consequences; G on this
process; the parametric claim of section 4. For each, "stands", "stands with the following
change", or "does not stand".
