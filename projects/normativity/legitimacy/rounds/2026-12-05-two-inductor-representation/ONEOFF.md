# T3′ for an unending horizon, and the computability of the gate

**Standing.** Proofs on paper. No machine has checked them and no outside reader has read them.
Provenance `ci-only`. Nothing here is a registered claim. The finite statements used are
declarations of `lean/Workspace/Deference/Contrib/CertifiedGate.lean` (`VERIFICATION.md` has
their register); "the file" below. T3′ is an additional probabilistic model and no consequence
of logical induction. All names are provisional.

## 1. From "for every $n$" to "ever"

**Setting.** That of the file: finite sets $O$ of observations, $A$ of acts, $M$ of models and
$B$ of bookkeeping states; a `World` $W$ with kernels $\kappa_\nu(p,a,\cdot)$ and a listed event
$E$ on executed records that is closed under extension; a `Protocol` $P$; a candidate-set map
$C$; a `Potential` $U$; a `Charge` $c$ for $(U,C)$; a budget $\Lambda\ge0$ with
`Complies P c Λ`; a model $\mu$ and a bookkeeping state $b$.

**(O1) The measure.** $\Omega:=(A\times B\times O)^{\mathbb N}$ with the product
$\sigma$-algebra. For each $n$ the protocol and the kernel of $\mu$ define a probability $\Pr_n$
on $(A\times B\times O)^n$: the weight of a sequence is the product over its steps of
$P.\mathrm{step}(p,b)(a,b')\cdot\kappa_\mu(p,a,o)$, $p$ the executed record and $b$ the
bookkeeping state before the step. Both factors sum to $1$ over the step's outcomes (`Protocol.sum`,
`World.ker_sum`), so $\Pr_{n+1}$ has marginal $\Pr_n$ on the first $n$ steps. The spaces are
finite, so by Kolmogorov's extension theorem there is a unique probability $\Pr_\mu$ on $\Omega$
whose marginal on the first $n$ steps is $\Pr_n$ for every $n$. Kolmogorov's theorem is cited
and not proved here.

**(O2) The finite quantities are probabilities of cylinder events.** Let $p_n(\omega)$ be the
executed record after $n$ steps, $E_n:=\{\omega:E(p_n(\omega))\}$ and
$X_n:=\{\omega:\mu\notin C(p_m(\omega))\text{ for some }m\le n\}$. By induction on $n$, unfolding
the recursions `ev` and `pexcl` of the file one step at a time:
$$\Pr_\mu(E_n)=\texttt{prob}\ P\ \mu\ n\ []\ b,\qquad \Pr_\mu(X_n)=\texttt{pexcl}\ W\ P\ C\ \mu\ n\ []\ b .$$
For the second, the recursion takes the value $1$ at a record where $\mu\notin C$ and otherwise
averages over the next step, which is the probability of the union over $m\le n$ decomposed by
the first step. This identification is argued here and is in no Lean declaration.

**(O3) Monotone limits.** $E$ is closed under extension (`World.E_ext`), so $E_n\subseteq E_{n+1}$;
$X_n\subseteq X_{n+1}$ by definition. Put $E_\infty:=\bigcup_nE_n$ ("$\mathcal E$ ever") and
$X_\infty:=\bigcup_nX_n$ ("$\mu$ is ever excluded"). By continuity of a probability along an
increasing union,
$$\Pr_\mu(E_\infty)=\lim_n\Pr_\mu(E_n)=\sup_n\Pr_\mu(E_n),\qquad \Pr_\mu(X_\infty)=\sup_n\Pr_\mu(X_n).$$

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

**Where Fatou's lemma enters, and why it does not here.** The representation's proof route for
T3′ stops the process $Y_k:=U_{\mu^\ast}(h_k)-\sum_{j<k}r_j$ at the first exclusion time $\tau$,
obtains $\mathbb E[Y_{k\wedge\tau}]\le Y_0$ for every $k$, and passes to $k\to\infty$ by Fatou
applied to $Y_{k\wedge\tau}+\Lambda\ge0$. That step is needed when the conclusion is read off a
limit of the stopped potential. In the file the induction bounds the probability of the event
by decision $n$ directly, the event is monotone in $n$, and continuity from below suffices. In
a model with infinitely many observations or models the same two steps go through once the
potentials and charges are measurable and the kernel expectations exist: the finite induction
becomes the supermartingale inequality for $Y_{k\wedge\tau}+\mathbf 1[\tau\le k]$, and (O3) is
unchanged. That general form is not written out.

**What the unending form does not say.** Nothing about a horizon-free potential being available:
`Potential` is data. In the witness of the file the potential is exact at every number of
decisions (`Signal.expo_eq_ind`); in a world where the reference policy can itself bring the
event about, a potential valid for every $n$ must bound the probability under the reference
policy of the event *ever* occurring from each record, which is the quantity §2 is about.

## 2. Computability of the gate

A gate that an algorithm can run needs, at each record $p$ and act $a$: the candidate set
$C(p)$, and a number $c(p,a)$ with $c(p,a)\ge\sup_{\nu\in C(p)}\mathrm{rise}_\nu(p,a)$.

1. **A finite class with rational kernels: the candidate set is computable.** `lik`, `mix` and
   `post` are finite sums and products of rationals, so `thr W δ p` is decidable for rational
   $\delta$ and prior weights. The witness's numbers are of this kind (`run.py`).
2. **A finite class does not make the potential computable.** The least potential of a model is
   $U^{\min}_\nu(p)=\Pr_\nu(\mathcal E\text{ ever}\mid p,\text{reference policy})$, the limit of
   the increasing sequence `expo ν n p`. Each term is computable; the limit is a real that is
   approximable from below. For kernels that depend on the whole record in a computable way no
   algorithm computes it from the description of the kernel: let the reference act at a record
   of length $n$ bring the event with probability $2^{-n}$ if a given machine halts in exactly
   $n$ steps and $0$ otherwise; then $U^{\min}([\,])>0$ exactly when the machine halts, so an
   algorithm deciding whether a charge of $0$ is valid, uniformly in the machine, would decide
   halting. So an exact charge is in general not available to an algorithm, and a certified
   upper bound has to be supplied with the model: it is the *certificate* of T3′. Any $U\ge U^{\min}$ that is superharmonic, is $1$ on the event and has
   computable one-step expectations serves, the constant $1$ included, at the price of a weaker
   bound.
3. **Finite state.** If each kernel depends on the record only through a state in a finite set
   with rational transition weights, $U^{\min}_\nu$ is the least nonnegative solution of a finite
   linear system with rational coefficients and is a computable rational. This is the case of
   the file's witness and of `ExposureGate.lean`'s horizon-bounded exposure.
4. **A countable class.** The coverage bound uses only that the likelihood ratio of the mixture
   to $\mu$ is a nonnegative supermartingale started at $1$, which holds for a countable mixture;
   the file proves it for a finite class. With infinitely many candidates the supremum in the
   charge is over an infinite set and a certificate must bound it uniformly. Not treated here.
