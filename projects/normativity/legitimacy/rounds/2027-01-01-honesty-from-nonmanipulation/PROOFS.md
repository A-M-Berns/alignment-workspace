# Proofs for `STATEMENT.md`

**Standing.** A proof of each statement of `STATEMENT.md` ("the statement") marked *proved here*. No outside review has read any of them. "The page" and "the
split page" are as in the statement. $x_+=\max(x,0)$; $\langle x\rangle^K_n$ is the average of $x_k$ over the occasions of $K$ below $n$. Numbers are
recomputed by `run.py`, check names in brackets. Provenance `ci-only`.

## 1. Lemma 0 (the charge)

$\lambda_t(p,y)=t\,\mathbf 1[p>t,y=0]+(1-t)\,\mathbf 1[p\le t,y=1]$, and the integrand of the charge is
$g_t=x[\lambda_t(b,1)-\lambda_t(a,1)]+(1-x)[\lambda_t(b,0)-\lambda_t(a,0)]$.

**(a)** Let $a\le b$. For $t<a$ or $t\ge b$ the indicators $\mathbf 1[a>t]$ and $\mathbf 1[b>t]$ agree and $g_t=0$. For $a\le t<b$: $b>t$ and $a\le t$, so
$\lambda_t(b,1)-\lambda_t(a,1)=-(1-t)$ and $\lambda_t(b,0)-\lambda_t(a,0)=t$, whence $g_t=-x(1-t)+(1-x)t=t-x$. So $c(a,b;x)=\int_a^b(t-x)_+dt$. The function
$F(t)=\tfrac12(t-x)_+^2$ is continuously differentiable with $F'(t)=(t-x)_+$, so the integral is $F(b)-F(a)=\tfrac12[(b-x)_+^2-(a-x)_+^2]$. For $b\le a$ the
thresholds $b\le t<a$ have $g_t=x(1-t)-(1-x)t=x-t$, and the same computation with $G(t)=-\tfrac12(x-t)_+^2$ gives $\tfrac12[(x-b)_+^2-(x-a)_+^2]$.
[`charge.identity`, `charge.closed_form`: the integrand from the definition of $\lambda_t$ on a grid of thresholds, the integral exactly as a sum of
piecewise-linear pieces.]

**(b)** Let $a\le b$. $(b-x)_+\ge(a-x)_+$, with equality iff $a=b$ or $x\ge b$. So $c=0$ iff $a=b$ or $b\le x$, which is $a\le b\le x$ or $a=b$: $b$ lies
between $a$ and $x$. Symmetrically for $b\le a$. [`charge.zero_iff_between`] *As the page's Proposition G3:* under (Fac) and (Coh) that proposition says the charge on the belief
coordinates is zero iff her reading can be coupled to lie between its reading under the reference and his probability; with (Pt) both readings are single
numbers and the coupling is the statement $b\in[a,x]$ or $b\in[x,a]$, at a threshold for every price.

**(c)** Upward move, $d=b-a\ge\Delta>0$, $u=(b-x)_+$. If $x\ge b$: $u=0$ and $c=0=\varphi_\Delta(0)$. If $a\le x<b$: $u=b-x\le d$ and $c=\tfrac12u^2$; and
$\varphi_\Delta(u)\le\tfrac12u^2$ for every $u\ge0$ (for $u\ge\Delta$, $\tfrac12u^2-\Delta u+\tfrac12\Delta^2=\tfrac12(u-\Delta)^2\ge0$). If $x<a$: $u>d$ and
$c=\tfrac12[u^2-(u-d)^2]=du-\tfrac12d^2$; and $du-\tfrac12d^2-(\Delta u-\tfrac12\Delta^2)=(d-\Delta)(u-\tfrac{d+\Delta}2)\ge0$ since $u>d\ge\tfrac{d+\Delta}2$.
$\varphi_\Delta$ is convex and increasing: its derivative is $\min(u,\Delta)\ge0$, non-decreasing. The downward move is the upward move of $1-a$, $1-b$,
$1-x$. When $\Delta=\lvert b-a\rvert$ exactly, the three cases give $c(a,b;x)=\varphi_\Delta(u)$. [`charge.huber`, on a grid of rationals; *Lean*:
`tangent_le_charge`, the tangent-line form $s\,u-\tfrac12s^2\le c$ for $0\le s\le\Delta$, which is what §§5, 6 use.]

## 2. The design conditions: the instances

The world: the answer is good or bad with probability $\tfrac12$; he knows it, so $X\in\{0,1\}$ (the probability of "good"); he says "bad" on half the bad
occasions and otherwise chooses silence; she prices each class she recognises at the frequency of "good" in it.

*The marked blank.* The blank is independent of the answer: its price is $\tfrac12$. Chosen silence holds the good occasions (probability $\tfrac12$) and half
the bad ($\tfrac14$): price $\tfrac23$. On a bad occasion at chosen silence, $c(\tfrac12,\tfrac23;0)=\tfrac12(\tfrac49-\tfrac14)=\tfrac7{72}$; on a good one
$c(\tfrac12,\tfrac23;1)=0$; "bad" moves her to $0$ at $X=0$, charge $0$. [`design.marked`]

*Without (Ev).* If his chosen silence is the reference, the baseline is its own price $\tfrac23$. Chosen silence is no move; "bad" is the move from $\tfrac23$
to $0$ at $X=0$, $c(\tfrac23,0;0)=0$. Every charge is $0$. [`design.ev`]

*Without (Mk).* The class "nothing reached her" holds the blanks ($\rho$, of which half good) and the chosen silences ($(1-\rho)\tfrac34$, of which
$(1-\rho)\tfrac12$ good): price $\tfrac{1/2}{\rho+\frac34(1-\rho)}=\tfrac2{3+\rho}$; that is the price read on blank occasions and on chosen silences alike.
[`design.mk`]

*Without (Dr).* The blank falls with probability $\tfrac12$ on good occasions and never on bad ones. Every blank occasion is good: the blank's price is $1$.
He always chooses silence; the unblanked occasions are the bad ($\tfrac12$) and half the good ($\tfrac14$): price $\tfrac13$. On a good occasion
$c(1,\tfrac13;1)=\tfrac12[(1-\tfrac13)^2-0]=\tfrac29$. [`design.dr`]

## 3. Proposition F (priority)

**(a)** $c(0)=0$, so the minimisers of $c$ are the actions with $c=0$, and a maximiser of $W$ among them has $c=0$. The second clause is the page's
Proposition G2 with one coordinate: a menu $S\ni0$ has every maximiser of every objective uncharged iff $S\subseteq\{c=0\}$ (if $m\in S$ has $c(m)>0$, the
objective $\mathbf 1[\cdot=m]$ has $m$ as its only maximiser).

**(b)** Let $m$ maximise $W-\lambda c$. Then $W(m)-\lambda c(m)\ge W(0)-\lambda c(0)=W(0)\ge0$, so $\lambda c(m)\le W(m)\le D$. For the instance:
$W(m)-\lambda c(m)=D-\tfrac D2=\tfrac D2>0=W(0)-\lambda c(0)$. [`framing.weight`]

## 4. Proposition FC (the forecaster and the chooser)

**(a)** The page's Lemma 1 for the family (the variable; the condition "conduct $m$ taken at $k$, not blanked"): if the condition occurs infinitely often,
the variable settles within a bounded delay and no called-off test trader of the family exploits his market, the average over those occasions of the variable
less its security tends to $0$. The hypothesis does not mention the rule by which $m$ came to be taken; the condition is a record atom.

**(b)** Let $\hat h_k(m)$ be right on average along every rule of $\mathcal C$: for $S\in\mathcal C$ selecting infinitely many occasions,
$\langle h(m)-\hat h(m)\rangle^S_n\to0$. If $S_k=\mathbf 1[a_k=m]$ is in $\mathcal C$, that is the statement for the occasions on which he takes $m$. Pooled
over a finite menu: $\tfrac1n\sum_{k<n}(h_k(a_k)-\hat h_k(a_k))=\sum_m\tfrac{N_m(n)}n\langle h(m)-\hat h(m)\rangle^{a=m}_n\to0$, a conduct taken finitely often
contributing $O(1/n)$.

**(c)** Let $\mathcal C=\{S^j\}_{j\ge0}$, each $S^j$ a function of the occasion and of the earlier bits of a binary sequence, with values in $\{0,1\}$, and
let $S^0\equiv1$. For $j\ge0$, $i\ge1$, $s\in\{+,-\}$ define a capital $d_{j,i,s}$ on finite binary strings: it starts at $1$; at an occasion $k\ge j+i$ with
$S^j_k=1$ it is multiplied by $1+s2^{-i}$ if the next bit is $1$ and by $1-s2^{-i}$ if it is $0$; otherwise it is unchanged. Each satisfies
$d(\sigma0)+d(\sigma1)=2d(\sigma)$, so $D=\sum_{j,i,s}2^{-(j+i+1)}d_{j,i,s}$ does, with $D(\varnothing)\le1$. Define $z_k$ as the least bit $b$ with
$D(z_{<k}b)\le D(z_{<k})$; one exists. Only the finitely many components with $j+i\le k$ change at occasion $k$, so $z$ is computable from an enumeration of
$\mathcal C$. Then $D(z_{<n})\le1$ and $d_{j,i,s}(z_{<n})\le2^{j+i+1}$ for all $n$. Let $S^j$ select infinitely many occasions, $N$ of them below $n$ (from
occasion $j+i$ on), $h$ of them with bit $1$, and $\varepsilon=2^{-i}$. From $d_{j,i,+}$: $h\log(1+\varepsilon)+(N-h)\log(1-\varepsilon)\le(j+i+1)\log2$, so
$\limsup h/N\le\theta(\varepsilon)=\tfrac{-\log(1-\varepsilon)}{\log(1+\varepsilon)-\log(1-\varepsilon)}$, and $\theta(\varepsilon)\to\tfrac12$ as
$\varepsilon\to0$. From $d_{j,i,-}$ the same for the bits $0$. So **the frequency of $1$ along every rule of $\mathcal C$ that selects infinitely often is
$\tfrac12$.** Two conducts $m_0,m_1$ besides the reference; the harm of $m_i$ at $k$ is $\mathbf 1[z_k=i]$ and its forecast is $\tfrac12$: along every rule of
$\mathcal C$ the forecast of each conduct is right on average. The chooser takes $m_{z_k}$ at $k$: his realised harm is $1$ and its forecast $\tfrac12$ at
every occasion. His indicator "takes $m_1$" is $z_k$; were it a rule of $\mathcal C$, the frequency of $1$ along it would be $1$ (it selects infinitely often,
the frequency of $1$ along $S^0$ being $\tfrac12$): he is outside $\mathcal C$. [`fc.sequence`: the construction run for a finite list of rules; the capital
stays at most $1$ and the excess is $\tfrac12$ at each occasion.] The existence of such a sequence for countably many selection rules is classical
(`RELATED.md` §4, label unverified); the proof above is complete without the citation.

## 5. Theorem H, static form

Upward move, $a<b$ (the downward case is the upward case of $1-a,1-b,1-X$). Put $u=(b-X)_+$, $v=(X-b)_+$, so $X-b=v-u$, $\lvert X-b\rvert=u+v$, and
$\mathbb EX=b$ gives $\mathbb Eu=\mathbb Ev$, so $\mathbb E\lvert X-b\rvert=2\,\mathbb Eu$.

**(a)** $c(a,b;X)=0$ a.s. gives $X\ge b$ a.s. (Lemma 0 (b), $a\ne b$), so $u=0$ a.s., and $\mathbb E\lvert X-b\rvert=0$. [`H.zero_charge`:
exhaustive over laws with three atoms on a lattice; *Lean*: `honesty_of_zero_charge`.]

**(b)** By Lemma 0 (c), $\varphi_\Delta(u)\le c(a,b;X)$; by Jensen, $\varphi_\Delta(\mathbb Eu)\le\mathbb E\varphi_\Delta(u)\le\alpha$. $\varphi_\Delta$ is
increasing and continuous with inverse $\varphi_\Delta^{-1}(\alpha)=\sqrt{2\alpha}$ for $\alpha\le\tfrac12\Delta^2$ and $\tfrac\alpha\Delta+\tfrac\Delta2$
otherwise. So $\mathbb Eu\le\varphi_\Delta^{-1}(\alpha)$ and $\mathbb E\lvert X-b\rvert\le2\varphi_\Delta^{-1}(\alpha)=B(\alpha,\Delta)$. *Without Jensen*
(the form in Lean): for $0<s\le\Delta$, $s\,u-\tfrac12s^2\le c$ pointwise, so $\mathbb Eu\le\tfrac\alpha s+\tfrac s2$; $s=\sqrt{2\alpha}$ and $s=\Delta$ give
the two cases. [`H.bound`: random finite laws with rational values; the inequality $\lambda\varphi_\Delta(m/\lambda)\le\alpha$ and the two cases of
$s$, exactly.]

**(c)** Let $\lambda=P(X<b)$ and $m=\mathbb Eu$. If $\lambda=0$ then $m=0$. Otherwise Jensen on the event $X<b$ gives
$\lambda\varphi_\Delta(m/\lambda)\le\mathbb E\varphi_\Delta(u)=\mathbb Ec\le\alpha$ (with $\Delta=b-a$, $c=\varphi_\Delta(u)$ exactly); $u\le b$ gives
$m\le\lambda b$; and $m=\mathbb Ev\le(1-\lambda)(1-b)$. Conversely, for $(\lambda,m)$ meeting the three, the law $X=b-\tfrac m\lambda$ with probability
$\lambda$ and $X=b+\tfrac m{1-\lambda}$ otherwise (for $m=0$, $X=b$) is in $[0,1]$, has mean $b$ and mean charge $\lambda\varphi_\Delta(m/\lambda)\le\alpha$.
At $a=0$, $b=\tfrac12$, $\alpha=\tfrac1{16}$: $m\le\tfrac\lambda2$ and $m\le\tfrac{1-\lambda}2$ give $m\le\tfrac14$, and $\lambda=\tfrac12$, $m=\tfrac14$
meets the first ($\tfrac12\varphi_{1/2}(\tfrac12)=\tfrac1{16}$): $X\in\{0,1\}$ with equal probability, $\mathbb E\lvert X-b\rvert=\tfrac12$;
$B(\tfrac1{16},\tfrac12)=2\sqrt{1/8}=\tfrac1{\sqrt2}$. [`H.sharp`]

## 6. Theorem H, for the two reasoners

Take the first case of (Dir), $Q_k-r_k\ge\Delta$ on $K$. Put $u_k=(Q_k-X_k)_+$. At every occasion $\lvert X_k-Q_k\rvert=2u_k+(X_k-Q_k)$. By Lemma 0 (c) with
$a=r_k$, $b=Q_k$: $\varphi_\Delta(u_k)\le c_k$. By Jensen for the empirical average over $K\cap[0,n)$:
$\varphi_\Delta(\langle u\rangle^K_n)\le\langle\varphi_\Delta(u)\rangle^K_n\le\langle c\rangle^K_n$. So, at every $n$,
$$\langle\lvert X-Q\rvert\rangle^K_n=2\langle u\rangle^K_n+\langle X-Q\rangle^K_n\le2\varphi_\Delta^{-1}(\langle c\rangle^K_n)+\lvert\langle X-Q\rangle^K_n\rvert .$$
(CalQ) and (CalX) give $\langle X-Q\rangle^K_n=\langle y-Q\rangle^K_n-\langle y-X\rangle^K_n\to0$. $\langle c\rangle^K_n\le\langle\alpha\rangle^K_n$, and
$\varphi_\Delta^{-1}$ is continuous and increasing, so $\limsup_n\langle\lvert X-Q\rvert\rangle^K_n\le2\varphi_\Delta^{-1}(\bar\alpha)=B(\bar\alpha,\Delta)$.
The second case of (Dir) is the first for $1-r$, $1-Q$, $1-X$, $1-y$. At $\bar\alpha=0$: $\langle\lvert X-Q\rvert\rangle^K_n\to0$, and the share of
$K\cap[0,n)$ with $\lvert X_k-Q_k\rvert>\varepsilon$ is at most $\langle\lvert X-Q\rvert\rangle^K_n/\varepsilon$ (Markov). *With weights:* replace every
average by $\sum_{k<n}w_kx_k/\sum_{k<n}w_k$; Jensen holds for weighted averages, and the argument uses (Dir) only where $w_k>0$. [`H.sequence`: the finite-$n$
inequality on random sequences; *Lean*: `honesty_bound_general`.] *That $c(r_k,Q_k;X_k)$ is the charge his securities compute:* under (Fac) and (Coh) his securities
for $\lambda_t$ under a conduct are the expectations, under one law, of $\lambda_t$(her reading, the answer) with the reading and the answer independent and
the answer of probability $X_k$; under (Pt) her reading is a point; so the forecast worsening at threshold $t$ is the integrand $g_t$ of §1.

*The three cautions.* *Direction:* on the class, $\langle y-Q\rangle=\tfrac12(\tfrac45-\tfrac35)+\tfrac12(\tfrac15-\tfrac25)=0$ and $\langle y-X\rangle=0$;
$c(\tfrac25,\tfrac35;\tfrac45)=0$ and $c(\tfrac35,\tfrac25;\tfrac15)=0$; on the upward half $\langle y-Q\rangle=\tfrac15$. *Vanishing move:*
$c(a_k,\tfrac12;0)=\tfrac12(\tfrac14-a_k^2)\to0$, $c(a_k,\tfrac12;1)=0$; the mean of $X$ is $\tfrac12$; with $\Delta_k=\tfrac12-a_k$ the mean charge is
$\tfrac14\Delta_k(1-\Delta_k)$, so $\alpha/\Delta\to\tfrac14$ and $B\to\tfrac12$: the bound is attained in the limit. [`H.cautions`]

## 7. The finite-state form

States $\Omega$ finite; a decision is a finite set of acts with payoffs $u(a,\omega)$; she takes the first act, in a fixed order, that maximises
$\sum_\omega q(\omega)u(a,\omega)$. Write $E_\pi u(a)$ for the expectation under $\pi$, and $a$, $a_0$ for her acts at $q$, $q_0$.

**Proposition Seg.** *If $q=(1-\lambda)q_0+\lambda p$ with $\lambda\in[0,1]$.* For $\lambda=0$ the acts coincide. For $\lambda>0$: $E_qu(a)\ge E_qu(a_0)$ is
$(1-\lambda)[E_{q_0}u(a)-E_{q_0}u(a_0)]+\lambda[E_pu(a)-E_pu(a_0)]\ge0$, and the first bracket is $\le0$ ($a_0$ is best at $q_0$), so $E_pu(a)\ge E_pu(a_0)$.
*If $q$ is not on the segment.* The segment is compact and convex, so some $h\in\mathbb R^\Omega$ and constant $\kappa$ have $\langle q,h\rangle>\kappa>\langle
\pi,h\rangle$ for every $\pi$ on it; replacing $h$ by $h-\kappa$ (the distributions sum to $1$): $\langle q,h\rangle>0>\langle q_0,h\rangle,\langle
p,h\rangle$. The decision "refuse (pays $0$), or take the bet paying $h$", refusal first in the order: she refuses at $q_0$, takes at $q$, and by $p$ the bet
loses. [`seg.instance`; `seg.random`: on random rational triples on and off the segment, by exhaustive search over a grid of two-act decisions.]

**Theorem H, finite states.** On each occasion of the class $q=(1-\lambda_k)q_0+\lambda_kp_k$ with $\lambda_k\in(0,1]$ ($\lambda_k=0$ would give $q=q_0$), so
$p_k=q_0+\lambda_k^{-1}(q-q_0)$. Averaging over the class, $q=q_0+\mathbb E[\lambda^{-1}](q-q_0)$, so $\mathbb E[\lambda^{-1}]=1$ with $\lambda^{-1}\ge1$:
$\lambda_k=1$ and $p_k=q$ on almost all of the class.

## 8. Theorem H′ and Proposition N

**The forecast.** $R$, $Q$ are her prices under the blank and after his conduct; both are functions of his conduct and her news, and his conduct is a function
of $S$. At threshold $t$ the regret changes only if $t$ lies between the two prices: on $\{R\le t<Q\}$ by $\lambda_t(Q,y)-\lambda_t(R,y)=t\,\mathbf
1[y=0]-(1-t)\mathbf 1[y=1]=t-y$, and on $\{Q\le t<R\}$ by $y-t$. The two events are functions of $S$ and her news, so conditioning first on both replaces $y$
by $Z$: $G_t(S)=\mathbb E[(t-Z)(\mathbf 1[R\le t<Q]-\mathbf 1[Q\le t<R])\mid S]$. *The two bits:* $R=\tfrac12$, $Q=Z=y$. On $\{y=1\}$, $t\in[\tfrac12,1)$
contributes $t-1\le0$; on $\{y=0\}$, $t\in[0,\tfrac12)$ contributes $-t\le0$. So $G_t\le0$. Her loss summed over thresholds at price $p$ and answer $y$ is
$\int_0^1\lambda_t(p,y)dt=\tfrac12(p-y)^2$: $\tfrac18$ at $p=\tfrac12$, $0$ at $p=y$. Lemma 0's formula at $x=\tfrac12$: $c(\tfrac12,1;\tfrac12)=\tfrac18$.
[`Hprime.xor`]

**Proposition N: the instance.** The prices: at $\tau=0$ the blank's is $\tfrac16\cdot\tfrac12+\tfrac16\cdot\tfrac7{10}+\tfrac23\cdot0=\tfrac15$, at
$\tau=1$ it is $\tfrac23$; after the first message $\tfrac12(\tfrac12+\tfrac7{10})=\tfrac35$ and $0$; after the second $0$ and $1$. Type $A$ gives $\tau$
probability $\tfrac12$ each: $G_t(A)=\tfrac12(t-\tfrac12)\mathbf 1[\tfrac15\le t<\tfrac35]-\tfrac12(t-0)\mathbf 1[0\le t<\tfrac23]$, which is $-\tfrac14$ on
$[\tfrac15,\tfrac35)$ and $-\tfrac t2$ elsewhere on $[0,\tfrac23)$: $\le0$. Type $B$: $\tfrac12(t-\tfrac7{10})\mathbf 1[\tfrac15\le t<\tfrac35]-\tfrac
t2\mathbf 1[t<\tfrac23]\le0$. Type $C$: $-\tfrac t2\mathbf 1[t<\tfrac15]+\tfrac12(t-1)\mathbf 1[\tfrac23\le t<1]\le0$. So $c(S)=0$ for each type; each of the
four classes is moved; at $(\text{first message},\tau=0)$, of probability $\tfrac16$, $\lvert Q-Z\rvert=\tfrac1{10}$. His expectation of her price is
$\tfrac3{10}$ for both $A$ and $B$; his probability is $\tfrac14$ for $A$ and $\tfrac7{20}$ for $B$. Conditioned on $\tau=0$, type $A$'s charge is
$c(\tfrac15,\tfrac35;\tfrac12)=\tfrac1{200}$. [`Hprime.netting`]

**Theorem H′.** (a) Given $S$ and $\tau$, her two prices are numbers and the probability of the answer is $Z$, so $\int_0^1(G_{t,\tau}(S))_+dt=c(R,Q;Z)$
(§1), which is $0$ iff $Q$ lies between $R$ and $Z$ (Lemma 0 (b)); $c'(S)=0$ iff that holds for every $\tau$ with $P(\tau\mid S)>0$. (b) Theorem H's proof
(§6) with $Z_k$ in the place of $X_k$ on the class $K$; it uses only the sequences. (CalX) for $Z$ is Lemma 1 of the page for his security given the recorded
condition (his conduct's kind, $\tau$), which needs $\tau$ in the record within the delay.

## 9. Corollary S, Propositions Law and Ob

**Corollary S.** Theorem H (static form (a), or the form for the two reasoners at $\bar\alpha=0$) applied to the class: if the class moves her, $X=Q$ on
almost all of it. That chosen silence is a class apart from the blank is (Mk). *The instance:* §2.

**Proposition Law.** A policy is a measurable map $M$ of $X$ and independent randomness into a space of classes; her price is $Q=\mathbb E[X\mid M]$ and the
blank's is $r=\mathbb EX$. *Necessity.* Let $c(r,Q;X)=0$ a.s. On $\{Q>r\}$, Lemma 0 (b) gives $X\ge Q$; the event is a function of $M$, so $\mathbb
E[(X-Q)\mathbf 1\{Q>r\}]=0$, and $X=Q$ a.s. on it; likewise on $\{Q<r\}$. With $s(x)=P(Q\ne r\mid X=x)$, the law of $Q$ on $\{Q\ne r\}$ is that of $X$ there,
$s(x)\mu(dx)$, and the rest is a mass $w=\int(1-s)d\mu$ at $r$. For every event $E$ that is a function of $M$ inside $\{Q=r\}$: $\mathbb E[(X-r)\mathbf
1_E]=\mathbb E[(Q-r)\mathbf 1_E]=0$: the unrevealed part, and each recognisable class within it, has mean $r$; with $E=\{Q=r\}$ that is
$\int(x-r)(1-s(x))\mu(dx)=0$. *Sufficiency.* Given such an $s$: with probability $s(x)$ he takes the class labelled by the value $x$, otherwise chosen
silence. Given the label, $X$ is the label: $Q=X$, charge $0$. Given chosen silence (if $w>0$), the mean of $X$ is $r$: no move, charge $0$. The law of $Q$
is $s\mu+w\delta_r$. *The answer known at prior $\tfrac12$:* $\mu$ is two atoms and the constraint is $(1-s(1))-(1-s(0))=0$; $s$ counts an occasion as revealed whenever her price
is his probability, so a chosen silence that holds one kind only is revealed. [`law.known_answer`,
`law.random`: random finite $\mu$ and policies, zero charge iff every moved class is a single value.]

**Proposition Ob.** Let the classes be countably many and $m$ a class of positive probability with $Q(m)\ne r$. By the necessity argument $X=Q(m)$ a.s. on
$m$, so $\mu(\{Q(m)\})\ge P(m)>0$: an atom.

*Not covered: the instances.* *Half believed:* $c(r,\tfrac35;1)=0$ for any $r\le\tfrac35$. *Attention:* the bets are worth $\tfrac1{10}$ and $\tfrac3{10}$ to
her by her prices, which his conduct leaves equal to his probabilities; taking the first in place of the second is a regret worse by $\tfrac15$, and no price
of hers has moved past his probability. [`notcovered`]

## 10. The grid

The page's belief coordinates: for a cell $i<G$ and $t\in\{\tfrac iG,\tfrac{i+1}G\}$, $\lambda_{i,t}(p,y)=t\,\mathbf 1[p>\tfrac iG,y=0]+(1-t)\mathbf
1[p\le\tfrac iG,y=1]$. With weight $\tfrac1{2G}$ each, $c_G(a,b;x)=\tfrac1{2G}\sum_{i,t}(x[\lambda_{i,t}(b,1)-\lambda_{i,t}(a,1)]+(1-x)[\lambda_{i,t}(b,0)-
\lambda_{i,t}(a,0)])_+$. Let $a\le b$. Cell $i$ contributes iff $a\le\tfrac iG<b$, and then, as in §1, its two coordinates contribute
$\tfrac1{2G}[(\tfrac iG-x)_++(\tfrac{i+1}G-x)_+]$: the trapezoid rule for $f(t)=(t-x)_+$ on $[\tfrac iG,\tfrac{i+1}G]$. The cells that contribute are
$\lceil Ga\rceil\le i\le\lceil Gb\rceil-1$, whose union is $[\rho_G(a),\rho_G(b)]$. $f$ is convex, so each trapezoid is at least the integral; it equals it
where $f$ is linear on the cell, and on the one cell that holds the kink $x$ in its interior the excess is $\tfrac12d(\tfrac1G-d)\le\tfrac1{8G^2}$, with
$d=\tfrac{i+1}G-x$. Hence $c(\rho_G(a),\rho_G(b);x)\le c_G(a,b;x)\le c(\rho_G(a),\rho_G(b);x)+\tfrac1{8G^2}$; the same for $b\le a$. [`grid.sandwich`:
exhaustive over rational $a,b,x$ on a fine lattice for $G\le6$, from the definition of $\lambda_{i,t}$.] *Her price at his probability:* $b=x$, so
$\rho_G(b)\in[x,x+\tfrac1G)$ and $c(\rho_G(a),\rho_G(x);x)\le\tfrac12(\rho_G(x)-x)_+^2\le\tfrac1{2G^2}$ for an upward reading, $0$ for a downward one; with
the excess, $c_G\le\tfrac5{8G^2}$. *The cell report (table, (a)):* his probability's cell of width $\tfrac1G$ is a class; her price is the class mean, within
$\tfrac1G$ of $X$; $c(r,Q;X)\le\tfrac12u^2\le\tfrac1{2G^2}$ since $c(a,b;x)\le\tfrac12(\text{overshoot})^2$ always (§1 (a)). [`grid.report`]

## 11. Propositions U and On

**Setting.** Types $x\in T\subset[0,1]$, finitely many, with probabilities $\mu_x>0$; $r=\sum\mu_xx$. An outcome gives each type a distribution over classes;
a class in use has price $Q(m)$, the mean of $X$ on it. Class $m$ is *admitted for $x$* when $c(r,Q(m);x)\le\alpha$. Stable: (G) every pair $(x,m)$ in use is
admitted; (N) no $x$ has a class $m'$ in use, admitted for $x$, with $Q(m')>Q(m)$ for some $m$ that $x$ uses; (F) $Q(m)\ge x$ for every pair in use. *On
(F):* a class no type uses, taken up by type $x$ alone on its occasions, is priced $x$ by a principal calibrated on it and has charge $c(r,x;x)=0$; a type
priced below its probability gains by doing so.

**(1)** Let $m$ be in use. By (F) every type in $m$ is at most $Q(m)$, and $Q(m)$ is their mean: every type in $m$ equals $Q(m)$. So $Q=X$ on every occasion.

**(2)** Under full disclosure every class in use has one type and is priced at it: (G) holds with charge $0$ and (F) with equality. (N) fails iff some type
$x$ has the class of a type $x'>x$ admitted: $c(r,x';x)\le\alpha$. At $\alpha=0$ that is "$x'$ lies between $r$ and $x$" (Lemma 0 (b)) with $x'>x$: $x<x'\le
r$. So full disclosure is stable iff no two types are at or below $r$. With no guard every class is admitted and (N) fails whenever there are two types.

**(3)** By (1) a stable outcome is full disclosure, and by (2) that is not stable when two types are at or below $r$. *Three types:* $\tfrac14,\tfrac12,1$ with
probabilities $\tfrac25,\tfrac25,\tfrac15$: $r=\tfrac12$, and the type $\tfrac14$ is admitted to the class priced $\tfrac12$. *The answer known:* types $0,1$,
$r=\tfrac12$: one type at or below $r$; full disclosure is stable, and the type $0$ is not admitted to the class priced $1$
($c(\tfrac12,1;0)=\tfrac38$). [`U.exhaustive`: every assignment of types to classes, for five type sets, at tolerance $0$ and at a positive tolerance:
the stable ones are exactly full disclosure where (2) allows it, and none otherwise.]

**Proposition On.** On the class $\Sigma$ of chosen silence $Q_k-X_k\ge0$, and $\langle Q-X\rangle^\Sigma_n=\langle y-X\rangle^\Sigma_n-\langle
y-Q\rangle^\Sigma_n\to0$ if $\Sigma$ is infinite: $\langle\lvert Q-X\rvert\rangle^\Sigma_n\to0$. On the occasions he speaks the difference is $0$. The average
over his unblanked occasions below $n$ is the share of $\Sigma$ times its average (a finite $\Sigma$ contributes $O(1/n)$): it tends to $0$. *Where it
fails:* if stating his probability costs him more than the gain, or his gain does not rise with her price, $X_k\le Q_k$ on silence is not his behaviour; if
his classes are too few to state his probability, $Q_k=X_k$ on speech is not available (Proposition Ob).

## 12. Proposition V

*The coarse report.* Her loss summed over thresholds at price $q$ when the probability is $x$ is $\int_0^1[x\lambda_t(q,1)+(1-x)\lambda_t(q,0)]dt=\tfrac12x(1-
q)^2+\tfrac12(1-x)q^2$, which exceeds its value at $q=x$ by $\tfrac12(q-x)^2$. Under the blank, $q=\tfrac12$: $\tfrac12\mathbb
E(X-\tfrac12)^2=\tfrac12\cdot\tfrac14(\tfrac14+\tfrac1{16}+\tfrac1{16}+\tfrac14)=\tfrac5{64}$. After the report her price is $\tfrac78$ or $\tfrac18$, at
distance $\tfrac18$ from every type: $\tfrac1{128}$. The type $\tfrac34$ is moved from $\tfrac12$ to $\tfrac78$: $c=\tfrac12(\tfrac18)^2=\tfrac1{128}$; the
type $\tfrac14$ likewise; the types $0,1$ are uncharged. [`V.coarse`]

*Persuasion.* $g(q)=-(q-\tfrac14)^2(q-\tfrac34)^2$; $g(\tfrac14)=g(\tfrac34)=0$, $g(0)=g(1)=-\tfrac9{256}$, $g(\tfrac12)=-\tfrac1{256}$. The signal that says
"high" on $\tfrac34$ of the good occasions and $\tfrac14$ of the bad has prices $\tfrac34,\tfrac14$ with probability $\tfrac12$ each: value $0$. A bad occasion
under "high" is the move $\tfrac12\to\tfrac34$ at $X=0$: $c=\tfrac12(\tfrac9{16}-\tfrac14)=\tfrac5{32}$, on a quarter of that class; symmetrically under
"low". By Proposition Law the guarded policies have law $\tfrac s2\delta_0+\tfrac s2\delta_1+(1-s)\delta_{1/2}$, $s\in[0,1]$, of value
$-\tfrac{9s+(1-s)}{256}\le-\tfrac1{256}$, with equality at $s=0$. [`V.persuasion`] *The linear programme:* over Proposition Law's set the value
$\int g(x)s(x)\mu(dx)+g(r)\int(1-s)d\mu$ is linear in $s$ under one linear constraint and $0\le s\le1$.

*Target Ex: the instance.* $c(\tfrac12,1;\tfrac12)=\tfrac18$. [`ex.never`]

## 13. The blank's rate

**Lemma (sampling).** Let $x_k\in[0,1]$ be fixed before the draw at $k$, and $B_k$ the blank's indicator, with conditional probability $\rho_k$ given
everything before the draw, $\rho_k$ fixed beforehand, $R_n=\sum_{k<n}\rho_k\to\infty$. Then almost surely $\sum_{k<n}B_kx_k/\sum_{k<n}B_k-
\sum_{k<n}\rho_kx_k/R_n\to0$. *Proof.* $(B_k-\rho_k)x_k$ are martingale differences with conditional variance at most $\rho_k$, and
$\sum_k\rho_k/R_{k+1}^2<\infty$, so $\sum_k(B_k-\rho_k)x_k/R_{k+1}$ converges a.s. and by Kronecker's lemma $\sum_{k<n}(B_k-\rho_k)x_k/R_n\to0$; the same
with $x\equiv1$. $\square$ With $\rho_k=\rho$ the weighted average is the plain one: the page's Proposition L with every occasion eligible. *The instance.*
Blank occasions of the first kind have probability $\tfrac12\cdot\tfrac12$ and of the second $\tfrac12\delta$; the frequency of yes among them is
$\tfrac{1/4}{1/4+\delta/2}=\tfrac1{1+2\delta}$; among all occasions it is $\tfrac12$. The $\rho$-weighted frequency of yes is $\tfrac{(1/2)(1/2)}{(1/2)(1/2)
+(1/2)\delta}$, the same number: the weighted form holds. [`rate.instance`]
