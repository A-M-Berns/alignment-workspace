# T3′ for an unending horizon, and the computability of the gate

**Standing.** Proofs on paper. No machine has checked them. Two outside mathematical readings
(reviews 62 and 63, `REVIEWS.md`), each of an earlier text with identifiers replaced by `[ref]`.
The second found no hole in Theorem O or in the non-computability arguments, given the finite
results with their stated hypotheses, and asked for the qualifications now in §2. Neither
checked the file's declarations: that `prob`, `pexcl`, `Potential` and the threshold set have
the recurrences and definitions (O2) and §2 attribute to them is a claim requiring inspection.
Nobody outside has read the present text. Provenance `ci-only`. Nothing here is a registered claim. The finite statements
used are declarations of `lean/Workspace/Deference/Contrib/CertifiedGate.lean`
(`VERIFICATION.md` has their register); "the file" below. T3′ is an additional probabilistic
model and no consequence of logical induction. All names are provisional.

## 1. From "for every $n$" to "ever"

**Setting.** That of the file: finite sets $O$ of observations, $A$ of acts, $M$ of models and
$B$ of bookkeeping states; a `World` $W$ with kernels $\kappa_\nu(p,a,\cdot)$ and a listed event
$E$ on executed records that is closed under extension; **one** `Protocol` $P$, candidate-set
map $C$, `Potential` $U$, `Charge` $c$ for $(U,C)$ and budget $\Lambda\ge0$ with
`Complies P c Λ`, the same at every number of decisions; a model $\mu$ and a bookkeeping state
$b$. Certificates or protocols that vary with the horizon do not define one unending statement.

**(O1) The measure.** $\Omega:=(A\times B\times O)^{\mathbb N}$ with the product
$\sigma$-algebra. For each $n$ the protocol and the kernel of $\mu$ define a probability $\Pr_n$
on $(A\times B\times O)^n$: the weight of a sequence is the product over its steps of
$P.\mathrm{step}(p,b)(a,b')\cdot\kappa_\mu(p,a,o)$, $p$ the executed record and $b$ the
bookkeeping state before the step. Summed over the step's outcomes,
$\sum_{a,b',o}P.\mathrm{step}(p,b)(a,b')\,\kappa_\mu(p,a,o)=\sum_{a,b'}P.\mathrm{step}(p,b)(a,b')=1$
(`World.ker_sum`, `Protocol.sum`), so $\Pr_{n+1}$ has marginal $\Pr_n$ on the first $n$ steps.
The spaces are finite, so by Kolmogorov's extension theorem there is a unique probability
$\Pr_\mu$ on $\Omega$ whose marginal on the first $n$ steps is $\Pr_n$ for every $n$.
Kolmogorov's theorem is cited and not proved here.

**(O2) The finite quantities are probabilities of cylinder events.** Let $p_n(\omega)$ be the
executed record after $n$ steps, $E_n:=\{\omega:E(p_n(\omega))\}$ and
$X_n:=\{\omega:\mu\notin C(p_m(\omega))\text{ for some }m\le n\}$; $m=0$ is the initial record.
Then, for the process started at a record $p$ and state $b$,
$$\Pr(E_n)=\texttt{prob}\ P\ \mu\ n\ p\ b,\qquad \Pr(X_n)=\texttt{pexcl}\ W\ P\ C\ \mu\ n\ p\ b ,$$
by induction on $n$. *Base.* `prob P μ 0 p b` is the indicator of $E(p)$ (`ev` at $0$ is
`W.ind p`), and `pexcl W P C μ 0 p b` is $1$ if $\mu\notin C(p)$ and $0$ otherwise: exclusion at
the initial record counts. *Step.* `prob` at $n+1$ is the average of `prob` at $n$ over the next
step, which is the probability of $E_{n+1}$ decomposed by the first step. `pexcl` at $n+1$ is
$1$ where $\mu\notin C(p)$ and otherwise the same average, which is the probability of the union
over $m\le n+1$ decomposed by the first step. Take $p=[\,]$. This identification is argued here
and is in no Lean declaration.

**(O3) Monotone limits.** $E$ is closed under extension (`World.E_ext`), so $E_n\subseteq E_{n+1}$;
$X_n\subseteq X_{n+1}$ by definition, whether or not the model later re-enters the candidate
set. Put $E_\infty:=\bigcup_nE_n$ ("$\mathcal E$ ever") and $X_\infty:=\bigcup_nX_n$ ("$\mu$ is
ever excluded"). By continuity of a probability along an increasing union,
$$\Pr_\mu(E_\infty)=\sup_n\Pr_\mu(E_n),\qquad \Pr_\mu(X_\infty)=\sup_n\Pr_\mu(X_n).$$

**Theorem O.** In the setting above,
$$\Pr_\mu(\mathcal E\text{ ever})\ \le\ \min\bigl\{1,\ U_\mu([\,])+\Lambda+\Pr_\mu(\mu\text{ is ever excluded})\bigr\}.$$
If $C$ is the relative-threshold set `thr W δ` with $\delta\ge0$, then
$\Pr_\mu(\mu\text{ is ever excluded})\le\delta$ and
$\Pr_\mu(\mathcal E\text{ ever})\le\min\{1,\ U_\mu([\,])+\Lambda+\delta\}$.

*Proof.* `cap` of the file with (O2): for every $n$,
$\Pr_\mu(E_n)\le U_\mu([\,])+\Lambda+\Pr_\mu(X_n)\le U_\mu([\,])+\Lambda+\Pr_\mu(X_\infty)$. The
right-hand side does not depend on $n$; take the supremum over $n$ on the left and use (O3).
For the threshold set, `pexcl_thr_le` with (O2) gives $\Pr_\mu(X_n)\le\delta$ for every $n$, and
(O3) gives $\Pr_\mu(X_\infty)\le\delta$. $\square$

No union bound over horizons, independence or Fatou's lemma is used: the file bounds the
probability of the event by decision $n$ directly, and the event is monotone in $n$.

**Beyond finite sets.** The continuity-from-below argument applies to any measurable
infinite-path model for which the same uniform finite-horizon probability inequalities have
been established. Extending those finite-horizon inequalities beyond finite spaces requires a
separate measurable-kernel argument, including the relevant integrability and drift
assumptions; it is not written here. A route through Fatou's lemma applied to the stopped
potential gives a statement about a limit inferior, and the existence of a limit and its
relation to the event would need a further argument.

**What "ever" rests on.** The one protocol, with its compliance, covers every later
event-relevant transition, what it executes after the budget is reached included: ceasing to
make discretionary decisions does not stop the environment, and a certified process that
covered only the steps up to the budget would not give the bound.

**What the unending form does not say.** Nothing about a horizon-free potential being available:
`Potential` is data. In the witness of the file the potential is exact at every number of
decisions (`Signal.expo_eq_ind`); in a world where the reference policy can itself bring the
event about, a potential valid for every $n$ must bound the probability under the reference
policy of the event *ever* occurring from each record, which is the quantity §2 is about.

## 2. Computability of the gate

A gate that an algorithm can run needs, at each record $p$ and act $a$: the candidate set
$C(p)$, a number $c(p,a)$ with $c(p,a)\ge\sup_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)$, and a
decidable test of $\mathrm{spent}+c(p,a)\le\Lambda$.

1. **The candidate set.** For a finite class it is computable when the kernels are *effectively
   given*: an algorithm returns the rational $\kappa_\nu(p,a,o)$ from $(\nu,p,a,o)$; the prior
   weights and $\delta$ are rational; and at records of mixture likelihood zero the posterior
   is given by a uniformly computable rational-valued convention, for example the prior. A
   convention that is merely declared could encode an undecidable set on the impossible
   records, and the claim is an algorithm at every input record. Then `lik`, `mix` and `post` are finite sums and products
   of rationals and `thr W δ p` is decidable. That each kernel value is rational is not enough:
   a rational-valued function of the record need not be computable. The witness's numbers are
   of this kind (`run.py`).
2. **The least potential is approximable from below and in general not computable.** With
   computable kernels, reference policy and event predicate, the least potential of a model at
   a record $p$ is the limit of the increasing sequence `expo ν n p`, the probability under the
   reference policy that the event has occurred $n$ decisions after $p$, for the process
   *started at* $p$: at a record of probability zero a conditional probability given the record
   defines nothing. Each term is computable, so the limit is approximable from below.
   *Why least.* Write $v_n(p)$ for that term and $v:=\sup_nv_n$, and let $U\ge0$ be
   superharmonic under the reference policy and at least the indicator of the event. By
   induction on $n$, $v_n\le U$: $v_0$ is the indicator, and $v_{n+1}(p)$ is $1$ on the event
   and otherwise the reference-step average of $v_n$, which is at most that of $U$, at most
   $U(p)$. So $v\le U$. The next-step sums are finite, so passing to the limit in them gives the
   same equation for $v$: $v$ is itself such a potential, and the least. That this is the
   file's `Potential` is a claim requiring inspection.
   - *No uniform algorithm.* Given a machine $e$, let the kernel under the reference act, at a
     record of length $n$, bring the event with probability $1$ if $e$ halts at step $n$
     exactly and with probability $0$ otherwise. It is rational and computable from $(e,p)$.
     The probability of the event ever occurring under the reference policy is $1$ if $e$ halts
     and $0$ if not, so an algorithm approximating it within $1/3$, uniformly in $e$, would
     decide halting.
   - *One model with a non-computable value.* With observations in a finite alphabet, let the
     reference policy's first steps select an index $e\ge1$ with probability $3\cdot4^{-e}$
     (stop with probability $3/4$ at each step, else continue; $\sum_{e\ge1}3\cdot4^{-e}=1$,
     `run.py`), then simulate machine $e$ one step per decision and bring the event if it
     halts. The kernel is rational and computable from the record, which carries the unbounded
     state. The probability of the event ever occurring is
     $r=\sum_{e\ge1}3\cdot4^{-e}h_e$, $h_e=\mathbf 1[e\text{ halts}]$. The value determines the
     bits: with $h_1,\dots,h_{e-1}$ known, the remainder
     $r-\sum_{e'<e}3\cdot4^{-e'}h_{e'}$ is at most $\sum_{e'>e}3\cdot4^{-e'}=4^{-e}$ if $h_e=0$
     and at least $3\cdot4^{-e}$ if $h_e=1$, so an approximation of $r$ within
     $\tfrac12\,4^{-e}$ decides $h_e$ by the threshold $2\cdot4^{-e}$. A computable $r$ would
     decide halting; $r$ is a non-computable real.
3. **What an executable gate needs.** Effectively given rational kernels as in 1; an algorithm
   returning, for each record and act, a rational $c(p,a)$ certified to bound the rise over the
   candidate set; and a rational budget. Accumulated spending starts at the rational $0$ and
   is updated by rational charges, so the acceptance test is a comparison of rationals. Computable real values alone would not make the comparison decidable. The
   certificate may be supplied with the model or constructed by an algorithm; an exact least
   potential is not needed, and any admissible potential serves, the constant $1$ included, at
   the price of a weaker bound. This is the *certificate* of T3′.
4. **Finite state.** If the process under the reference policy has an effective finite-state
   representation with rational transition probabilities, and the event is an absorbing target
   set of states, then the probabilities of ever hitting the target are computable rationals:
   the least nonnegative solution of the finite reachability equations, $1$ on the target and
   $0$ on the states that cannot reach it. Kernels that depend on the record through a finite
   state do not give this alone: the reference policy and the event may still depend on the
   whole record. The file's witness and `ExposureGate.lean`'s horizon-bounded exposure are of
   the finite-state kind.
5. **A countable class.** The coverage bound uses that the likelihood ratio of the mixture to
   $\mu$ is a nonnegative supermartingale started at $1$, which holds for a countable mixture
   with a normalised prior; the file proves it for a finite class. An algorithm for a countable
   class would need in addition effective mixture likelihoods and threshold comparisons, a
   representation of the candidate set, and a certificate bounding the rise uniformly over
   infinitely many candidates. Not treated here.
