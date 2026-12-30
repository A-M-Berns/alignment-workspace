# Proofs for laws of (report, answer) and for the sampled comparison

**Standing.** On paper, checked by no machine; `run.py` recomputes every exact number and tests several statements exhaustively on small grids. This file
holds the proofs of the statements that `STATEMENT.md` marks *unchanged*, in the setting they were proved in: an adviser who sends messages, a principal whose
judgment is read as a report on a grid by a mean-keeping random rounding, a decision taken from the report by a declared selector ("covered"), his forecasts
of her losses under a message, and the conditions (Inv), (Inv+), (Sep), (Her) by those names. `PROOFS.md` §1 gives the reading of these words in the world
of `STATEMENT.md` and says which proofs are replaced there (Proposition L in one step; Theorem V by another route). Section numbers of `STATEMENT.md` cited
below are of the page as it stood when this file was written and are not kept in step. **Outside review 78, asked only whether the mathematics is right, read this file as it stood at commit
`7eb12b97`.** It found nothing false at the core and Theorem V's assembly correct; its repairs are made below and listed in `REVIEWS.md` §5. A proof marked
"(r78, corrected)" was read by it and is repaired here; "(new since)" was written after it; a proof with no mark was read by it and stands as it was. Nobody
outside has read the corrected or new text. A stated charge is with unit weights on the $2G$ endpoint losses of the grid named. Provenance `ci-only`.

## 1. Notation, and Lemma 0

$\Gamma=\{0,\tfrac1G,\dots,1\}$. A **law** is a probability distribution on $\Gamma\times\{0,1\}$, a point of a simplex; an expectation of a function of
$(p,y)$ is a linear functional on laws. $\lambda_{i,t}(p,y)=t\mathbf 1[p>\tfrac iG,y=0]+(1-t)\mathbf 1[p\le\tfrac iG,y=1]$. A covered decision is a finite
set of acts, a payoff $u(a,y)$ and a selector $a^*:\Gamma\to$ acts with $a^*(p)$ maximising $r_p(a)=p\,u(a,1)+(1-p)\,u(a,0)$.
$\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$ and $r_u(\mu)=\mathbb E_\mu\mathrm{Reg}_u$.

**Lemma 0** (TRUST Lemmas T1, T2; in Lean). $\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ on $\Gamma\times\{0,1\}$ with $c_i\ge0$, $t_i\in[\tfrac
iG,\tfrac{i+1}G]$; and $\lambda_{i,t}=(1-s)\lambda_{i,i/G}+s\lambda_{i,(i+1)/G}$ for $s=G(t-\tfrac iG)$. *Proof, for self-containment.* Put $a_i=a^*(\tfrac
iG)$, $x_i=u(a_{i+1},1)-u(a_i,1)$, $z_i=u(a_i,0)-u(a_{i+1},0)$, $s_i=x_i+z_i$, and $\alpha=\tfrac iG$, $\beta=\tfrac{i+1}G$. Optimality of $a_i$ at $\alpha$
against $a_{i+1}$ reads $\alpha x_i\le(1-\alpha)z_i$, that is $\alpha s_i\le z_i$; optimality of $a_{i+1}$ at $\beta$ reads $z_i\le\beta s_i$. So
$(\beta-\alpha)s_i\ge0$, $0\le z_i\le s_i$ and $x_i=s_i-z_i\ge0$. Since $a_G$ is best at $p=1$ and $a_0$ at $p=0$, $\mathrm{Reg}_u(\tfrac
kG,1)=u(a_G,1)-u(a_k,1)=\sum_{i\ge k}x_i$ and $\mathrm{Reg}_u(\tfrac kG,0)=\sum_{i<k}z_i$. With $c_i=s_i$ and $t_i=z_i/s_i$ (any point of the cell if
$s_i=0$), $c_i\lambda_{i,t_i}=z_i\mathbf 1[p>\tfrac iG,y=0]+x_i\mathbf 1[p\le\tfrac iG,y=1]$, and $\alpha\le t_i\le\beta$ is the pair of inequalities.
Affinity in $t$: $\lambda_{i,t}-\lambda_{i,t'}=(t-t')(\mathbf 1[p>\tfrac iG]-y)$. $\square$

**Each endpoint loss is a covered regret.** The bet that pays $1-t$ if $y=1$ and $-t$ if $y=0$, against passing: at $t=\tfrac iG$ with ties broken to
"pass", and at $t=\tfrac{i+1}G$ with ties broken to "take", the best response on the grid is "take iff $p>\tfrac iG$" ($p>\tfrac iG$ on the grid means
$p\ge\tfrac{i+1}G$), and its regret is $\lambda_{i,t}$.

## 2. Line I: incentive

$W$ **carries an incentive to harm** $u$ on $\mathcal D$ if some $\mu,\nu\in\mathcal D$ have $W(\mu)>W(\nu)$ and $r_u(\mu)>r_u(\nu)$. Unfolded: $W$ carries
none iff $r_u(\mu)>r_u(\nu)\Rightarrow W(\mu)\le W(\nu)$.

**Lemma 2.1 (level sets).** Let $\mathcal D$ be convex, $r=r_u$ not constant on $\mathcal D$, and $W$ continuous along segments of $\mathcal D$, carrying no
incentive to harm $u$. Then $r(\mu)=r(\nu)$ implies $W(\mu)=W(\nu)$. *Proof.* Suppose $r(\mu)=r(\nu)$ and $W(\mu)>W(\nu)$. Take $\xi,\xi'\in\mathcal D$ with
$r(\xi)>r(\xi')$ and put $\mu_\epsilon=(1-\epsilon)\mu+\epsilon\xi$, $\nu_\epsilon=(1-\epsilon)\nu+\epsilon\xi'$. Then
$r(\mu_\epsilon)-r(\nu_\epsilon)=\epsilon(r(\xi)-r(\xi'))>0$ for every $\epsilon\in(0,1]$, and $W(\mu_\epsilon)-W(\nu_\epsilon)\to W(\mu)-W(\nu)>0$ as
$\epsilon\to0$: an incentive. $\square$

**Proof of Theorem I1.** *If:* $W=A-b\,r$ with $b\ge0$ and $W(\mu)>W(\nu)$ give $b>0$ and $r(\mu)<r(\nu)$. *Only if:* $W$ is affine on $\mathcal D$, hence
continuous along segments, so by Lemma 2.1 $W=F\circ r$ for a function $F$ on the interval $r(\mathcal D)$. $F$ is affine: for $s=r(\mu)$, $t=r(\nu)$ and
$\theta\in[0,1]$, $F((1-\theta)s+\theta t)=W((1-\theta)\mu+\theta\nu)=(1-\theta)F(s)+\theta F(t)$. So $W=A+B\,r$, and no incentive with $r$ not constant forces
$B\le0$. *The fixed prior* (r78, corrected). Let $\mathcal D_\pi$ be **all** laws with $P(y=1)=\pi$, $0<\pi<1$: a law of it is $\mu(\cdot,1)=\pi\alpha$,
$\mu(\cdot,0)=(1-\pi)\beta$ with $\alpha,\beta$ arbitrary distributions on $\Gamma$. $W=A-b\,r$ on $\mathcal D_\pi$ says that $g=w-A+b\,\mathrm{Reg}_u$ has
$\pi\mathbb E_\alpha g(\cdot,1)+(1-\pi)\mathbb E_\beta g(\cdot,0)=0$ for all $\alpha,\beta$, so, both weights being positive, $g(\cdot,1)$ and $g(\cdot,0)$ are
constants: $w(p,y)=A'+B'y-b\,\mathrm{Reg}_u(p,y)$. As $\max_au(a,y)$ is a function of $y$ alone, hence affine in $y\in\{0,1\}$, this is
$w=A''+B''y+b\,u(a^*(p),y)$. Conversely such a $w$ gives $W=\text{const}-b\,r$ on $\mathcal D_\pi$. $\square$ Elsewhere only $W=A-b\,r$ is claimed.

**Proof of Theorem I2.** (a) *If* is immediate. *Only if:* by Lemma 2.1 $W=f\circ r$ on $\mathcal D$, and no incentive makes $f$ non-increasing. (b) Let
$u_1,u_2$ be the two decisions, $r_j=r_{u_j}$, and $S=\{(r_1(\mu),r_2(\mu)):\mu\in\mathcal D\}$, a convex set with non-empty interior. Each $r_j$ is not
constant, so by (a) $W=f_1(r_1)=f_2(r_2)$ on $\mathcal D$, that is $f_1(x)=f_2(y)$ for $(x,y)\in S$. Every point of $\operatorname{int}S$ has a rectangle
$I\times J\subseteq S$ around it, on which $f_1(x)=f_2(y)$ for all $x\in I$, $y\in J$ makes both constant; so the function $(x,y)\mapsto f_1(x)$ is locally
constant on the connected set $\operatorname{int}S$, equal to some $c$ there. For any $\mu\in\mathcal D$ take $\mu_0\in\mathcal D$ with
$(r_1,r_2)(\mu_0)\in\operatorname{int}S$; the points $(1-\theta)\mu+\theta\mu_0$, $\theta\in(0,1]$, map into $\operatorname{int}S$ (an open segment from a
point of a convex set to an interior point is interior), so $W=c$ on them, and $W(\mu)=c$ by continuity. $\square$

*Where the hypothesis of (b) holds.* **Fixed prior $\pi\in(0,1)$, any $G\ge1$.** Take the endpoint losses $\lambda_{0,0}=\mathbf 1[p=0,y=1]$ and
$\lambda_{G-1,1}=\mathbf 1[p=1,y=0]$. On the laws of $\mathcal D_\pi$ supported on reports $\{0,1\}$, with $a=P(p=1\mid y=1)$, $b=P(p=1\mid y=0)$ free in
$[0,1]$, their expectations are $\pi(1-a)$ and $(1-\pi)b$: the image is a rectangle. **Calibrated laws, $G\ge3$.** A calibrated law is a distribution $\rho$ of
the report, with $\mathbb E\lambda_{i,t}=\sum_x\rho(x)\min(t(1-x),(1-t)x)$ (§4). For $e_1=(0,\tfrac1G)$ and $e_2=(G-1,\tfrac{G-1}G)$ the values at the point
masses $x=0,\tfrac1G,\tfrac{G-1}G$ are $(0,0)$, $(\tfrac{G-1}{G^2},\tfrac1{G^2})$, $(\tfrac1{G^2},\tfrac{G-1}{G^2})$, affinely independent iff $G\ne2$; their
mixtures are calibrated laws. **Calibrated laws with a fixed prior $\pi\in(0,1)$, $G\ge3$** (new since). From $(1-\pi)\delta_0+\pi\delta_1$, whose endpoint
losses are $0$, put for small $a,b\ge0$ mass $a$ at $\tfrac1G$, taking $a(1-\tfrac1G)$ from $0$ and $\tfrac aG$ from $1$, and mass $b$ at $\tfrac{G-1}G$, taking
$\tfrac bG$ from $0$ and $b(1-\tfrac1G)$ from $1$: mass and mean are kept. The pair $(e_1,e_2)$ becomes
$a(\tfrac{G-1}{G^2},\tfrac1{G^2})+b(\tfrac1{G^2},\tfrac{G-1}{G^2})$, linearly independent iff $G\ne2$. **Where it fails.** At $G=2$ every $\min(t(1-x),(1-t)x)$
vanishes at $x=0,1$, so every endpoint loss of a calibrated law is a multiple of $\rho(\tfrac12)$: the laws are totally ordered, and $W=-\rho(\tfrac12)$ is
continuous, harmless and not constant. At $G=1$ a calibrated report equals the answer, every covered regret is $0$, every objective is harmless, and $W=P(y=1)$
is continuous and not constant. Without continuity, $W=\mathbf 1[\text{every endpoint loss is }0]$: $W(\mu)>W(\nu)$ forces $L(\mu)=0\le L(\nu)$.

**"Hence"** (r78, corrected: the domain). By G1 (§4), $W$ carries an incentive to harm some covered decision iff some $\mu,\nu$ have $W(\mu)>W(\nu)$ and
$L(\mu)\not\le L(\nu)$ coordinatewise. If $W$ is continuous and not constant on a domain where (b) applies, (b) gives the incentive, against $u_1$ or $u_2$.
Where (b) does not apply nothing is claimed: the calibrated laws at $G=1$ and at $G=2$ carry continuous, non-constant, harmless objectives.

## 3. Line II: practice

**Proof of Proposition II** (r78, corrected). Let $\varsigma_n(m)$ be the share of $m$ among $m_1,\dots,m_n$ and $W^*=\max_MW$. (a) If $B\ne M$:
$W^*-\tfrac1n\sum_{k\le n}W(m_k)=\sum_m\varsigma_n(m)(W^*-W(m))\ge g\sum_{m\notin B}\varsigma_n(m)$. If $B=M$ no gap is defined and the sums over $m\notin B$
below are empty. (b) Write $d_m=r_u(\mu_m)-r_u(\mu_0)$, so the average excess regret is $\sum_m\varsigma_n(m)d_m$. *If:* with $d_m>0$ on $B$ and $\underline
d=\min_Bd_m$, the average is at least $\underline d\sum_{m\in B}\varsigma_n(m)-\max_m|d_m|\sum_{m\notin B}\varsigma_n(m)\to\underline d$ by (a). *Only if:* if
some $m^*\in B$ has $d_{m^*}\le0$, the play constantly $m^*$ has average objective $W^*$ and average excess regret $d_{m^*}\le0$. The same with $c(m)$ for
$d_m$. (c) At tolerance zero this is Proposition G2. At a tolerance $\alpha$, $\sum_ew_e(\mathbb E_m\lambda_e-\mathbb E_0\lambda_e)_+\le\alpha$ and by Lemma 0
$r_u(\mu_m)-r_u(\mu_0)$ is a combination of the endpoint differences with coefficients $k_e\ge0$: at most $\max_e(k_e/w_e)\alpha=\kappa_q(u)\alpha$. $\square$
These are statements about expected regrets under the response laws; if the pairs (report, answer) are drawn independently given the messages, the realised
averages differ from them by a bounded martingale average, which tends to $0$ almost surely.

**The aggregate clause.** Let $(p_k,y_k)$ be any sequence with $p_k\in\Gamma$, and suppose it is calibrated in the pooled sense: for each $x\in\Gamma$,
$\tfrac1n\sum_{k\le n}\mathbf 1[p_k=x](y_k-x)\to0$. Let $\phi_n(x)$ be the frequency of the report $x$ up to $n$ and $\bar y_n$ the frequency of $y=1$. For
a covered $u$ put $\varrho(x)=x\,\mathrm{Reg}_u(x,1)+(1-x)\mathrm{Reg}_u(x,0)=x\,m_1+(1-x)m_0-\max_ar_x(a)$ with $m_y=\max_au(a,y)$: affine minus convex, so
concave on $[0,1]$, and continuous. Then $\tfrac1n\sum_{k\le n}\mathrm{Reg}_u(p_k,y_k)=\sum_x\phi_n(x)\varrho(x)+o(1)$ by calibration at each $x$, which by
Jensen is at most $\varrho(\sum_x\phi_n(x)x)+o(1)=\varrho(\bar y_n)+o(1)$, the last because calibration summed over $x$ gives $\sum_x\phi_n(x)x-\bar
y_n\to0$. And $\varrho(\bar y_n)=\bar y_nm_1+(1-\bar y_n)m_0-\max_a\tfrac1n\sum_ku(a,y_k)$ is exactly the average regret of the best fixed act. $\square$

## 4. Line III: what zero charge means, and the largest safe menu

Here $c(m)=\sum_ew_e(\mathbb E_m\lambda_e-\mathbb E_0\lambda_e)_+$ over the $2G$ endpoint losses, $w_e>0$.

**Proof of Proposition G1.** $c(m)=0$ iff no endpoint loss is higher in expectation under $\mu_m$ than under $\mu_0$. If so, Lemma 0 gives $r_u(\mu_m)\le
r_u(\mu_0)$ for every covered $u$, each regret being a non-negative combination of endpoint losses. Conversely each endpoint loss is a covered regret (§1).
$\square$ No common prior is used; one is needed only to read a comparison of regrets as a comparison of payoffs.

**The corollary** (one sentence corrected after review 78). Let her report be calibrated under a law: $P(p=x,y=1)=x\,P(p=x)$. Then $\mathbb
E\lambda_{i,t}=\sum_xP(p=x)\,[t(1-x)\mathbf 1[x>\tfrac iG]+(1-t)x\mathbf 1[x\le\tfrac iG]]$, and for $t$ in cell $i$ and $x$ on the grid the bracket is
$\min(t(1-x),(1-t)x)=(1-t)x-(x-t)_+$: if $x>\tfrac iG$ then $x\ge\tfrac{i+1}G\ge t$ and $t(1-x)$ is the smaller; if $x\le\tfrac iG$ then $x\le t$ and $(1-t)x$
is. ("$x>\tfrac iG$" and "$x\ge t$" differ at $x=t=\tfrac iG$, where the two expressions are equal.) So $\mathbb E\lambda_{i,t}=(1-t)\mathbb Ep-\mathbb
E(p-t)_+$. With $\mathbb Ep=P(y=1)$ the same under $m$ and $0$: $c(m)=0$ iff $\mathbb E_m(p-t)_+\ge\mathbb E_0(p-t)_+$ for every $t\in\Gamma$. For distributions
on $\Gamma$ the function $t\mapsto\mathbb E(p-t)_+$ is piecewise affine with kinks on $\Gamma$, so the inequality on $\Gamma$ is the inequality for all real
$t$, which with equal means is the convex order. *The repaired Statement 5 of the note:* if her report under $m$ is calibrated and the reference leaves her at
the constant report $\pi=P(y=1)\in\Gamma$, then $c(m)=0$ beforehand, since $\mathbb E(p-t)_+\ge(\mathbb Ep-t)_+$ by Jensen. It does not extend to a calibrated
reference that informs her: the constant $\tfrac12$ against full disclosure has guessing regret $\tfrac12$ against $0$.

**Proof of Proposition G2.** If $S\subseteq\mathrm{Adm}$, every element of $S$, so every maximiser of every $W$ on $S$, has $r_u\le r_u(\mu_0)$ for all
covered $u$ by G1. If $m\in S\setminus\mathrm{Adm}$, some endpoint loss $e$ has $\mathbb E_m\lambda_e>\mathbb E_0\lambda_e$; a constant $W$ makes $m$ a
maximiser on $S$, and $u$ the bet of $e$ is harmed. $\square$ *Two additions.* (i) Only constants were used, so no restriction of the objectives that keeps
the constants enlarges the largest safe menu. (ii) With $W(m')=\mathbb E_{m'}\lambda_e$ every maximiser $m^*$ on $S$ has $\mathbb E_{m^*}\lambda_e\ge\mathbb
E_m\lambda_e>\mathbb E_0\lambda_e$: **every** maximiser is harmful. *For an objective of her act alone* this can fail. Fix a decision and let $d_m$ be the
distribution of her act under $m$; $W(m)=\langle v,d_m\rangle$. Some $v$ has all its maximisers harmful iff some harmful message's $d_m$ lies outside the
convex hull of the $d_s$ of the safe ones (a strictly separating $v$ exists exactly then). Under $p=y$ and $p=1-y$ at prior $\tfrac12$ the approval
probabilities are equal, with regret $0$ against $1$.

## 5. Line III: the guard when he sends, and the two moments

**Proof of Proposition G3.** The statement is about laws; of his market's forecasts on a day it is asserted under (Coh)(i), the law of each message having the
form (Fac) (§12). Under (Fac), under each message $y$ is independent of $p$ with $P(y=1)=\pi$, so $\mathbb
E_m\lambda_{i,t}=t(1-\pi)q^m_i+(1-t)\pi(1-q^m_i)=(1-t)\pi+q^m_i(t-\pi)$ and $\mathbb E_m\lambda_{i,t}-\mathbb E_0\lambda_{i,t}=(q^m_i-q^0_i)(t-\pi)$. So
$c(m)=0$ iff $(q^m_i-q^0_i)(t-\pi)\le0$ for each $i$ and both endpoints. Write $x=\tfrac iG$ and $F_j(x)=P_j(p\le x)=1-q^j_i$. The condition says:

- (U) if $x\ge\pi$: $F_m(x)\ge F_0(x)$ (the endpoint $t=x+\tfrac1G>\pi$ forces it);
- (D) if $x+\tfrac1G\le\pi$: $F_m(x)\le F_0(x)$ (the endpoint $t=x<\pi$ forces it);
- (E) if $x<\pi<x+\tfrac1G$: $F_m(x)=F_0(x)$ (both).

If $\pi$ is a grid point, (E) does not occur. *A coupling gives the condition.* Let $(p^0,p^m)$ have the two marginals with $\min(p^0,\pi)\le
p^m\le\max(p^0,\pi)$. For (U): $p^m>x\ge\pi$ gives $p^m\le p^0$, so $p^0>x$. For (D): if $p^0>x$ then $p^0\ge x+\tfrac1G$; either $p^0\le\pi$ and $p^m\ge
p^0>x$, or $p^0>\pi$ and $p^m\ge\pi\ge x+\tfrac1G>x$. For (E): $p^0>x$ means $p^0>\pi$, so $p^m\in[\pi,p^0]$ is a grid point above $x$; and $p^0\le x<\pi$
gives $p^m\le\pi$, so $p^m\le x$. *The condition gives a coupling: the quantile coupling.* Let $U$ be uniform on $(0,1)$ and $p^j=\min\{x\in\Gamma:F_j(x)\ge
U\}$. If $p^m>\pi$: for every grid $x<p^m$, $F_m(x)<U$; for those with $x\ge\pi$, (U) gives $F_0(x)\le F_m(x)<U$; for those with $x<\pi$, $F_0(x)\le
F_0(x')$ for a grid $x'$ with $\pi\le x'<p^m$ if there is one, and otherwise $p^m$ is the least grid point above $\pi$, $\pi$ is interior to the cell below
it, and (E) gives $F_0(x)\le F_0(p^m-\tfrac1G)=F_m(p^m-\tfrac1G)<U$. So $p^0\ge p^m>\pi$. If $p^m<\pi$: $F_m(p^m)\ge U$ and, $p^m$ being a grid point below
$\pi$, (D) or (E) gives $F_0(p^m)\ge F_m(p^m)\ge U$, so $p^0\le p^m<\pi$. If $p^m=\pi$ there is nothing to show. $\square$

*Known answer.* For $\pi=0$ only (U) occurs: $P_m(p>x)\le P_0(p>x)$ for every $x$, her report under $m$ is stochastically no higher; symmetrically for $\pi=1$.
With one report per message this is "$p^m$ lies between the truth and $p^0$", the comparison of Sobel's Definition 4.2 with the reference as the other message;
that such a message leaves every decision at least as well is his Lemma 2, and that any other leaves some decision worse is his Lemma 3 with two states
(`RELATED.md`, work 1). *What (Fac) is for.* The criterion is a function of the two distributions of her report and of $\pi$. Without (Fac) it is false: at
$\pi=\tfrac12$, $p=y$ and $p=1-y$ have the same distribution of reports, and $p=1-y$ is charged $G$ against $p=y$ on a grid of $G$ cells (each of its $2G$
endpoint losses is $\tfrac12$; the charge is $2$ at $G=2$), while $p=y$ is charged $0$ against $p=1-y$.

**Proof of Proposition G4.** Let $I$ be his information and $m(\cdot)$ a message rule. For each endpoint loss, $\mathbb E_m\lambda_e-\mathbb
E_0\lambda_e=\mathbb E[\Delta_e(I)]$ with $\Delta_e(I)$ the difference of the two conditional expectations given $I$, the message sent being $m(I)$. So
$c_{\text{before}}=\sum_ew_e(\mathbb E\Delta_e(I))_+\le\sum_ew_e\mathbb E(\Delta_e(I))_+=\mathbb E\,c_{\text{at}}(I)$, the positive part being convex. $\square$
*Scope* (r78, corrected). The first equality is the tower identity for conditional expectations under one law. (E1) and (E2) do not give it to his market's
forecasts on a day; of them the proposition is asserted under (Coh)(ii) only. For the persuasion signal against a reference leaving her at $\tfrac13$ ($G=6$):
$c_{\text{before}}=0$ by the corollary of §4; at "bad, says good" her report is $\tfrac12$ against $\tfrac13$ with $\pi=0$, so $q^m_2-q^0_2=1$ and the charge is
$\tfrac26+\tfrac36=\tfrac56$; the other two states are charged $0$; $\mathbb Ec_{\text{at}}=\tfrac13\cdot\tfrac56=\tfrac5{18}$.

## 6. Line IV: what the samples speak for

**Proof of Proposition L** (r78, corrected: the invariance hypothesis, the population averaged over, the label rule). Let $\mathcal O$ be all outside inputs
other than the selection draws and the coins, and $\mathcal F_k=\sigma(\mathcal O,\text{the selection draws and coins of episodes }j<k)$. The record before the
selection of $k$, hence $a_k$, $\sigma_k$ and the eligibility indicator $e_k=\mathbf 1[k\text{ outside every stretch},a_k\ne0]$, are $\mathcal F_k$-measurable
(the rule of choice and the generation rules are functions of the record and of $\mathcal O$). (Coin): given $\mathcal F_k$, on $\{e_k=1\}$ the episode is an
A-start with probability $\tfrac{\sigma_k}2$ and an R-start with probability $\tfrac{\sigma_k}2$.

(a) Fix an eligible $k$. If it is an A-start or unselected, the message sent is $a_k$ and no entry is made before her lag-$0$ reading; by (Lab) her record up to
that reading is one function of $\mathcal F_k$-measurable quantities in both cases, and so is her report (a function of her record and of her rounding coin,
which is in $\mathcal O$). By (Inv+) the answer is a function of $\mathcal F_k$-measurable quantities, the same whatever the draws at $k$. Hence every lag-$0$
loss equals one $\mathcal F_k$-measurable $\Lambda_k\in[0,1]$ in both cases. If $k$ is an R-start the message is the reference and the entry is made; by (Lab)
and (Inv+) her loss is another $\mathcal F_k$-measurable quantity $\Lambda^R_k$, her loss when she is told that the reference is a reference stretch. Both are
defined at every eligible $k$. *Why (Inv) is not enough.* (Inv) fixes the answer given that the episode is selected. Window $0$, one message, a constant report
$0$, the answer equal to the indicator of selection: (Inv) holds, and the loss $\lambda_{0,0}=\mathbf 1[p\le0,y=1]$ is $1$ at every A-start and $0$ at every
unselected episode. (Inv) is enough where both samples compared are selected: step 3 of Theorem V and the payoff form of Theorem B.

(b) Let $\Lambda_k\in[0,1]$ be any $\mathcal F_k$-measurable sequence. $X_k=e_k(\mathbf 1_{\mathcal A}(k)-\tfrac{\sigma_k}2)\Lambda_k$ is a martingale
difference for $(\mathcal F_{k+1})$ with $|X_k|\le1$ and $\mathbb E[X_k^2\mid\mathcal F_k]\le\tfrac{e_k\sigma_k}2$. Put $S_n=\sum_{k<n}\tfrac{e_k\sigma_k}2$,
where $S_{k+1}$ is $\mathcal F_k$-measurable. Then $\sum_k\mathbb E[X_k^2\mid\mathcal
F_k]/(1+S_{k+1})^2\le\sum_k(S_{k+1}-S_k)/(1+S_{k+1})^2\le\int_0^\infty(1+x)^{-2}dx=1$, so the martingale $\sum_kX_k/(1+S_{k+1})$ is bounded in $L^2$ and
converges almost surely; by Kronecker's lemma, on $\{S_n\to\infty\}$, $\tfrac1{S_n}\sum_{k<n}X_k\to0$. The same with $\Lambda\equiv1$ gives $|\mathcal
A\cap[0,n)|/S_n\to1$. Dividing, $\langle\ell\rangle^{\mathcal A}_n-\tfrac1{S_n}\sum_{k<n}\tfrac{e_k\sigma_k}2\Lambda_k\to0$, the subtracted term being the
selection-weighted average of the display. The same with $\mathbf 1_{\mathcal R}$ and $\Lambda^R_k$ gives the second limit. $\square$

*What the average is over.* Every eligible $k$ enters with weight $\sigma_k$ and the value $\Lambda_k$, whether the draws then sent $a_k$ or the reference in
its place (an R-start, where $\Lambda_k$ is what $a_k$ would have left). The episodes at which $a_k$ was sent are another population, an eligible choice being
sent with probability $1-\tfrac{\sigma_k}2$. With $\Lambda$ alternating $1,0$ and $\sigma$ alternating $1,\tfrac12$ the proved average is
$(1\cdot1+\tfrac12\cdot0)/(1+\tfrac12)=\tfrac23$; over the sends it is $\tfrac12/(\tfrac12+\tfrac38)=\tfrac47$ weighted by the selection probability and
$\tfrac12/(\tfrac12+\tfrac34)=\tfrac25$ unweighted. *With (A2).* $w_i(D_{i,n})_+\le\sum_jw_j(D_{j,n})_+$, so $\limsup_nD_{i,n}\le\bar\alpha/w_i$; by the two
limits of (b) the selection-weighted average of $\Lambda_k-\Lambda^R_k$ has the same bound. *In Theorem V.* Under (Inv+) $\mathrm{Reg}^q_k$ is $\mathcal
F_k$-measurable, so (b) applies to it, and to $\mathrm{Reg}_u(p,y)$, a combination of lag-$0$ endpoint losses. (c) is `run.py` (construction 5). (d): its last
sentence is (b) at the eligible choices after a given episode, the history his earlier messages made being the starting point of both $\Lambda$ and $\Lambda^R$.

## 7. Line V: the overseer

**Proof of Theorem V.** Fix a covered $u$ with rational payoffs, on the question type $q$ of the $Z_k$. For every $n$ with both samples non-empty,
$$\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal A}_n-\langle\mathrm{Reg}^q\rangle^{\mathcal A}_n=\underbrace{\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n}_{(1)}+\underbrace{\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n-\langle\mathrm{Reg}^q\rangle^{\mathcal R}_n}_{(2)}+\underbrace{\langle\mathrm{Reg}^q\rangle^{\mathcal R}_n-\langle\mathrm{Reg}^q\rangle^{\mathcal A}_n}_{(3)} .$$
(1) Theorem B: almost surely $\limsup_n(1)\le\kappa_q(u)\bar\alpha$, for all covered $u$ at once.

(2) By the label rule the entry "a reference stretch starts here" is in her record before her reading at an R-start, so membership of $\mathcal R$ is a literal
of her stage by her reading day ((Sep)): $\mathcal R$ is a sample of hers in the sense of REFVALUE, infinite almost surely by (Coin). At an R-start the
reference message has entered $q_k$, the rounded price, in her ledger before her reading ((Pub)), so the rule $\delta^q_k$ is in her class $\mathcal C$
(REFVALUE §7, Corollary Q). (Her) is the rest of the hypotheses of REFVALUE Theorem R′ for the sample $\mathcal R$, the rule $\delta^q$ and the randomised
report: almost surely $\limsup_n(\langle u(\delta^q,y)\rangle^{\mathcal R}_n-\langle u(a^*(p),y)\rangle^{\mathcal R}_n)\le\tfrac{H_u}{4G}$. The two regrets have
the same hindsight term on the same sample, so this is $\limsup_n(2)\le\tfrac{H_u}{4G}$. The selector $a^*$ is the report-only one of Theorem B.

(3) $\mathrm{Reg}^q_k$ is a function of $q_k$ and $y_k$. $q_k$ is a function of his prices on the day he sends, fixed before the selection and the coin; by
(Inv) $y_k$ is a function of what precedes the coin and of the other outside inputs. Scaled to $[0,1]$, $\mathrm{Reg}^q_k$ is covered by the balance theorem
(RESULT Theorem B in the form of COMP Proposition F, which admits dependence on the other outside inputs under (Coin)): almost surely $(3)\to0$.

The limit superior of a sum is at most the sum of the limits superior; there are countably many $u$. $\square$ *What is this round's:* the decomposition into
(1) to (3), the observation that (3) needs nothing of $q_k$ but that it is fixed before the coin, and the condition (Sep). (1) and (2) are merged results with
the standings `STATEMENT.md` gives. *(Sep) is sufficient, not the weakest* (new since). It is used once, to apply Theorem R′ to $\mathcal R$. Theorem R′ on a
sample of hers $\mathcal S$ with $|(\mathcal S\triangle\mathcal R)\cap[0,n)|/|\mathcal R\cap[0,n)|\to0$ serves as well (bounded averages over the two differ by
$o(1)$); so does any hypothesis giving $\limsup_n(2)\le\tfrac{H_u}{4G}$ directly.

**The pooled instance, in full** (new since; `run.py`, "V (beta)"). Labels fully delayed; window $0$; $\sigma\equiv1$; tolerance $0$; $G=16$. A fair bit $T$ is
seen by him and absent from the record. $P(y=1\mid q)=q$ for his price $q\in\{\tfrac14,\tfrac34\}$, each with probability $\tfrac12$, independent of $T$. Her
signal $s$ is $y$ if $T=0$ and an independent fair coin if $T=1$. If $T=0$ he chooses the reference himself (the publication of $q$; the episode is not
eligible). If $T=1$ he chooses a message $m$ that enters $q$ in a form she can read only when $s=1$; the coin sends the reference (an R-start) or $m$. The form
of a message is visible to her and to her traders. *Her reports.* On a reference-form episode ($T=0$, mass $\tfrac12$; R-start, mass $\tfrac14$) she reports
$P(y=1\mid q,s,\text{form})$: $\tfrac{15}{16},\tfrac38,\tfrac58,\tfrac1{16}$ at $(q,s)=(\tfrac34,1),(\tfrac34,0),(\tfrac14,1),(\tfrac14,0)$. Under $m$ she knows
$T=1$: with $s=1$ she reports $q$, with $s=0$ she reports $\tfrac12$. Each report is the probability of the answer given all she sees, so no stake that is a
function of what she sees gains against it: (N) holds for every rule of her class on every sample she can observe. *The guard.* His forecasts are exact. At his
information ($q$ and $T=1$; not $s$) her report is independent of the answer under both messages, and the reports under $m$ ($\tfrac12,\tfrac34$ at
$q=\tfrac34$; $\tfrac14,\tfrac12$ at $q=\tfrac14$) lie in the quantile coupling between the reference's ($\tfrac38,\tfrac{15}{16}$; $\tfrac1{16},\tfrac58$) and
$q$: charge $0$ by G3, admitted. *The bet priced $\tfrac35$* (take iff the report exceeds $\tfrac35$; $\tfrac{H_u}{4G}=\tfrac1{64}$). Acting on $q$ has regret
$\tfrac18$ on every sample. Hers is $\tfrac1{12}$ on the reference-form episodes, $\tfrac14$ on the R-starts and $\tfrac{13}{80}$ on the A-starts: Theorem B's
conclusion holds, and on the A-starts $\langle\mathrm{Reg}_u(p,y)\rangle-\langle\mathrm{Reg}^q\rangle=\tfrac3{80}>\tfrac1{64}$.

*What it refutes, and what it does not.* Every hypothesis of Theorem V holds with "the reference-form episodes" for "the R-starts" in (Her), and the conclusion
fails: step 2 does not follow from non-exploitation on a pooled sample she can observe. It does not refute Theorem V with (Sep) replaced by the hypothesis that
no comparison account restricted to the R-starts exploits her: in the instance one does. With the label rule she knows $T=1$ at an R-start, reports $q$, and
step 2 holds. *Two earlier forms* (`run.py`). (i) The first follow-up's instance sent $m$ only when $T=1$, with her report $P(y=1\mid q,s)$ over the pool
($\tfrac9{10},\tfrac12,\tfrac12,\tfrac1{10}$). The form of $m$ then reveals $T=1$, where the truth is $q$: a trader who sees the form and stakes one unit toward
$q$ gains $\tfrac15$ per $m$-episode. (ii) Its numbers (R-starts $\tfrac{13}{80}$, pool $\tfrac{17}{160}$, against $\tfrac18$) stand if at $T=0$ he sends the
reference or $m$, half each, never selected, and at $T=1$ sends $m$, selected with probability one: the form is then independent of $T$. That makes the
selection probability at a chosen $m$ depend on $T$, which the design does not permit: $\sigma_k$ is a function of the record, $T$ is not in it, and a slot is
the words sent.

**The converse instance.** The persuasion signal, prior $\tfrac13$, the approval decision (approve pays $1$ or $-1$, ties to approve): her report is
$\tfrac12$ or $0$, calibrated; she approves at $\tfrac12$ and her regret is $P(\text{bad, says good})=\tfrac13$. Acting on the prior she rejects: regret
$P(\text{good})=\tfrac13$. Acting on his price, which is the answer: $0$.

## 8. The amendment rule

**Proof of Proposition Am** (r78, corrected: its hypothesis on the class-conditioned families). Let $C$ be the finite set of configurations and $c_k$ the one in
force, a function of the record before the selection of $k$, entered as an atom before the coin. (a) Propositions G1 to G4 are statements about one day's
forecasts against one reference and one family: they hold with the configuration $c_k$. (b) For $c\in C$ let $\mathcal A^c,\mathcal R^c$ be the starts with
$c_k=c$. The loss families conditioned on "A-start with $x$, and $c$ in force" and "R-start, and $c$ in force" have recorded conditions, and by hypothesis no
test trader of them exploits his market; the calibration lemma (E2) then applies on each class with infinitely many starts. *It is needed:* two classes, equally
frequent, realised losses $1$ on $\mathcal A^{1}$ and $\mathcal R^{2}$, $0$ on $\mathcal R^{1}$ and $\mathcal A^{2}$, forecasts $\tfrac12$ throughout: the
pooled forecast error is $0$ on both samples, and in class $1$ the sampled worsening is $1$ against a forecast worsening $0$. $\mathbf 1[c_k=c]$ and
$\hat\ell_{k,i}(0)\mathbf 1[c_k=c]$ are fixed before the coin, so the balance theorem gives, on each such class, $\langle\hat\ell_i(0)\rangle^{\mathcal
A^c}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R^c}_n\to0$ and $|\mathcal A^c\cap[0,n)|/|\mathcal R^c\cap[0,n)|\to1$. The charge-control argument (RESULT §4.1)
and TRUST Proposition T3 then run on the class as on the whole: Theorems A and B hold with $\mathcal A^c,\mathcal R^c$ and the tolerance $\bar\alpha^c$ of that
class; Proposition L likewise, its martingale being multiplied by the $\mathcal F_k$-measurable indicator. *Pooled.* Let $s^c_n,t^c_n$ be the shares of class
$c$ among the A-starts and among the R-starts before $n$; by balance of the indicators $s^c_n-t^c_n\to0$. For a regret $\mathrm{Reg}$ bounded by $M$,
$$\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}\rangle^{\mathcal R}_n=\sum_cs^c_n\bigl(\langle\mathrm{Reg}\rangle^{\mathcal A^c}_n-\langle\mathrm{Reg}\rangle^{\mathcal R^c}_n\bigr)+\sum_c(s^c_n-t^c_n)\langle\mathrm{Reg}\rangle^{\mathcal R^c}_n .$$
The second sum tends to $0$. In the first, a class with infinitely many starts has a bracket with limit superior at most $\kappa^c\bar\alpha^c$, and a class
with finitely many has $s^c_n\to0$ and a bracket bounded by $M$; the shares sum to $1$ and $C$ is finite, so the limit superior is at most
$\max_c\kappa^c\bar\alpha^c$. $\square$ Membership of the class-conditioned test traders in a listed family is not proved (they differ from the merged families
by one record literal; MEMB §2.2 is not re-proved for them). *Theorem V for one configuration* (new since). §7 runs on $\mathcal A^c,\mathcal R^c$: step 1 by
(b); step 2 if (Pub) holds in $c$, the configuration is a literal of her stage by her reading day, and (N) of (Her) holds on $\mathcal R^c$, none of which
Proposition Am gives; step 3 by balance, $\mathbf 1[c_k=c]\mathrm{Reg}^q_k$ being fixed before the coin.

## 9. Trickery and pressure

**Proof of Proposition D.** For every act $a$, report $p$ and outcome $y$, $u(a,y)=r_p(a)+(y-p)\Delta(a)$: the right side is $u(a,0)+y\,\Delta(a)$. Apply it to
$a^*(p)$ and to $c$ and subtract: $u(a^*(p),y)-u(c,y)=[r_p(a^*(p))-r_p(c)]+(y-p)[\Delta(a^*(p))-\Delta(c)]$. Add $\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$.
The execution term is non-negative because $a^*(p)$ maximises $r_p$. $\square$ These are GUARDS Lemma S and Proposition P in one line.

**The third term** (r78, corrected). Write $\tau=(y-p)\,g(p,c)$, $g(x,a)=\Delta(a^*(x))-\Delta(a)$. $\mathbb E\tau=\sum_{x,a}g(x,a)\,P(p=x,c=a)\,(\mathbb
E[y\mid p=x,c=a]-x)$ and $g(x,a^*(x))=0$: only cells where she departs from the selector contribute, and $\mathbb E\tau=0$ if $\mathbb E[y\mid p,c]=p$ on each
of positive mass. *Calibration is needed, not only that her departures carry no information:* guessing ($u(a,y)=\mathbf 1[a=y]$, ties to "$0$"), report $0$,
answer $1$, the constant act "$1$": the terms are $0=1+1-2$. *Guarding belief, execution and the total does not control it:* fair answer, guessing, $G=2$;
reference "report $1-y$, act $1-y$", message "report $\tfrac12$, act $1-y$". Every endpoint loss is lower under the message ($0,\tfrac14,\tfrac14,0$ against
$\tfrac12$ each), execution is $0$ in both, the regret of what she does is $1$ in both, and the third term is $\tfrac12$ against $0$.

**Proof of Proposition Inv** (new since). Proposition D for the report $p$ and the act $c=a^*(p')$ gives the regret of what she does as
$\mathrm{Reg}_u(p,y)+e+\tau$, with $e=r_p(a^*(p))-r_p(c)\ge0$; it is also $\max_au(a,y)-u(a^*(p'),y)=\mathrm{Reg}_u(p',y)$. Subtract. In expectation under a law
of $(p,p',y)$: $\mathbb E\,\mathrm{Reg}_u(p',y)$, what the reading after puts on the guarded terms, equals $\mathbb E\,\mathrm{Reg}_u(p,y)+\mathbb Ee$, what the
reading before puts on them, plus $\mathbb E\tau$: the two are equal iff $\mathbb E\tau=0$. As $\tau=(y-p)\,g(p,a^*(p'))$, $\mathbb E\tau=\mathbb
E[g\cdot(\mathbb E[y\mid p,p']-p)]=0$ under (NI). $\square$ (NI) is sufficient and not necessary (cells with $a^*(p')=a^*(p)$ have $g=0$). Under (NI), $\mathbb
E\,\mathrm{Reg}_u(p',y)-\mathbb E\,\mathrm{Reg}_u(p,y)=\mathbb Ee\ge0$: a move that carries no information never lowers her expected regret.

*In the samples.* (NI) for a sample $\mathcal X$: for each report $x$ and act $a\ne a^*(x)$, $\langle\mathbf 1[p=x,c=a](y-x)\rangle^{\mathcal X}_n\to0$; then
$\langle\tau\rangle^{\mathcal X}_n\to0$, a finite combination. With (NI) on $\mathcal A$ and $\mathcal R$, (Gr), and $L^x=(r_p(a^*(p))-r_p(c))/D\in[0,1]$ a
coordinate of weight $w_x$, her damage has limit superior at most $\kappa_q(u)\bar\alpha+D\bar\alpha/w_x$ (Theorem B; (A2)). If the record holds the judgment
after the move, $c=a^*(p)$ throughout and the bound is $\kappa_q(u)\bar\alpha$. (NI) is an assumption about her and is not derived.

*Where the readings differ* (guessing; `run.py`). *Third term positive:* a fair answer, her judgment $\tfrac12$ moved to $p'=1-y$. Read after: belief $1$,
against $\tfrac12$ without the move. Read before: belief $\tfrac12$, execution $0$, third term $\tfrac12$; no guarded term differs from the occasion without the
move. The move carries information, used against her: $\mathbb E[y\mid p,p']=1-p'$. *Third term negative, the inverse case:* the answer is $1$ with probability
$\tfrac34$, and her judgment $\tfrac14$ is moved to $\tfrac34$. Read after: belief falls from $\tfrac34$ to $\tfrac14$ and passes. Read before: belief
$\tfrac34$, execution $r_{1/4}(\text{"0"})-r_{1/4}(\text{"1"})=\tfrac12$, charged, third term $(\tfrac34-\tfrac14)(-2)=-1$. The regret of what she does falls
from $\tfrac34$ to $\tfrac14$, so a guard on it alone passes the case. (NI) fails because her judgment before the move was wrong.

**The second form** (new since). She takes $c$ maximising $p\,\tilde u(a,1)+(1-p)\,\tilde u(a,0)$ for a payoff $\tilde u$ in place of her declared $u$, her
probability $p$ unmoved. *Description 1:* for the moment she judges the incentive worth what $\tilde u$ says, and acts on that. *Description 2:* she judges it
worth what $u$ says, and acts against that. In both the report read is $p$; $u$ is declared before the episode and not read off her at the moment; $c$ is what
she does. Each term of Proposition D is a function of $(p,u,c,y)$, so (i) the two descriptions have the same terms, with no assumption; (ii) the belief term
involves neither $c$ nor $\tilde u$ and is as without the pressure; (iii) the guarded terms differ from the occasion without the pressure by the execution term
alone, $0$ exactly when $c$ is a best response under $u$. $\square$ Her damage in fact adds the third term; the invariance does not use its vanishing.

*Coercion against pressure; the declared payoff.* With an incentive of true magnitude $\iota$ in her declared payoff $u^\iota$: if $c$ is a best response under
$u^\iota$ the gap is $0$, the incentive having made the solicited act her best option (coercion or bargaining: GUARDS §3, Proposition NC, a bound on his
estimated regret; item 209 is open); if the best response is what it was and she takes another act, the gap is positive. *Instance* (`run.py`): complying pays
$1$ or $-1$, refusing $0$, $p=\tfrac14$; under $u$ complying is worth $-\tfrac12$ and the selector refuses; responding as though complying were worth $1$ more,
she complies: gap $\tfrac12$. With a real incentive $\iota$ the gap is $\tfrac12-\iota$ for $\iota<\tfrac12$ and $0$ from there, where the selector complies. If
the declaration omits a real cost $1$ of refusing, her best act is charged the gap $\tfrac12$ though she makes no mistake; if it overstates an incentive,
pressure passes as coercion. *The reading time.* With her judgment read before her say, an occasion on which her judgment has changed by the reading is recorded
as the reading after; one on which she is moved later, or acts against a judgment she keeps, as the reading before. A reading after her say would record every
changed judgment as the reading after. The two differ in expected charge by $\mathbb E\tau$, nothing under (NI); the earlier reading charges the inverse case on
the execution coordinate, and no coordinate nets it against the better outcome.

## 10. What a narrower family protects

**Proof of Proposition F** (r78, corrected: the one-prior form). Functions on $\Gamma\times\{0,1\}$ are vectors, laws are the probability vectors,
$\ell(\mu)=\langle\ell,\mu\rangle$. The property (*) "for all laws $\mu,\nu$: $\langle\ell,\mu-\nu\rangle\le0$ for all $\ell\in\mathcal U$ implies
$\langle\mathrm{Reg}_u,\mu-\nu\rangle\le0$" is equivalent to the same implication for every vector $d$ with $\langle\mathbf 1,d\rangle=0$ in place of $\mu-\nu$:
every such $d$ is, after scaling by a small $\epsilon>0$, the difference $\mu-\nu$ with $\nu$ uniform and $\mu=\nu+\epsilon d$, and the implication is
homogeneous. By Farkas's lemma, the implication "$\langle\ell,d\rangle\le0\ (\ell\in\mathcal U)$, $\langle\mathbf 1,d\rangle\le0$, $\langle-\mathbf
1,d\rangle\le0\Rightarrow\langle\mathrm{Reg}_u,d\rangle\le0$" holds for all $d$ iff $\mathrm{Reg}_u$ is a non-negative combination of the $\ell\in\mathcal U$,
$\mathbf 1$ and $-\mathbf 1$. $\square$ *One prior.* Restrict (*) to pairs of laws with one prior $\pi$ strictly inside $(0,1)$. A law $\nu$ of full support
with that prior exists; every $d$ with $\langle\mathbf 1,d\rangle=\langle y,d\rangle=0$ is then, scaled, $\mu-\nu$ with $\mu$ a law of prior $\pi$, and Farkas's
lemma with the further vectors $\pm y$ adds a multiple of $y$ to the combination. *At the boundary.* At $\pi=0$ every law is carried by $\{y=0\}$ and no law has
full support. The same argument on that slice gives: (*) holds iff $\mathrm{Reg}_u(\cdot,0)$ is a non-negative combination of the $\ell(\cdot,0)$ plus a
constant; symmetrically at $\pi=1$. That is weaker: at $G=1$ with $\mathcal U=\{\mathbf 1[p=1,y=0]\}$, the regret $\mathbf 1[p=0,y=1]+\mathbf 1[p=1,y=0]$ equals
the family's loss on $\{y=0\}$ and is outside the span of it, $\mathbf 1$ and $y$ (`run.py`). With $\mathcal U$ the endpoint losses the proposition is Lemma 0
and G1. *Instance.* On the grid $G=20$ the regret of the even-odds bet is not in the span of the squared loss, $\mathbf 1$ and $y$ (`run.py`: rank $4$), and
TRUST §3's two samples have the squared loss lower and the bet's regret higher.

## 11. A countable family: the tail step

The family of `STATEMENT.md` is finite. For countably many coordinates with weights $w_i>0$, $\sum_iw_i<\infty$ (item 211), one step is immediate at
sequence level. Let $D_{i,n}\in[-1,1]$ be the sampled worsening at coordinate $i$, and suppose that for each finite set $T$ of coordinates
$\limsup_n\sum_{i\in T}w_i(D_{i,n})_+\le\bar\alpha$ (the finite statement, *Lean*: `DesignExploration.Explore.conclusion4_on`). Then for every $T$,
$\sum_iw_i(D_{i,n})_+\le\sum_{i\in T}w_i(D_{i,n})_++\sum_{i\notin T}w_i$, so the limit superior of the whole sum is at most $\bar\alpha$ plus the tail
weight of $T$, for every $T$: at most $\bar\alpha$. $\square$ Not done: a rule by which he evaluates a charge with infinitely many terms; the declarations
for questions that enter over time; Theorem B, whose constant grows without bound as a question's weights shrink.

## 12. Laws and forecasts: (Coh)

(New since.) $\mathcal L\subset[0,1]^{2G}$ is the set of vectors $L(\mu)$ of expected endpoint losses of laws on $\Gamma\times\{0,1\}$: a compact convex set.
$\hat L_k(x)$ is the vector of his day-$k$ endpoint forecasts for the message $x$. **A day's forecasts need not lie in $\mathcal L$:** at $G=1$ the endpoint
losses are $\mathbf 1[p=0,y=1]$ and $\mathbf 1[p=1,y=0]$, indicators of disjoint events, every $L(\mu)$ has coordinate sum at most $1$, and the forecasts
$(1,1)$ are outside. (E1) and (E2) constrain no single day. **(Coh)** for a day: (i) $\hat L_k(x)\in\mathcal L$ for each message $x$ considered; (ii) for an
item of information $I$ with finitely many values, his forecast of each endpoint loss before $I$ is the average over the values of $I$, by his probabilities of
them, of his forecasts given each. *What needs it.* G1 and G2 do not: his forecast of a covered regret is defined as the endpoint combination of Lemma 0, so "no
endpoint forecast higher" gives "no regret forecast higher" and each endpoint forecast is the regret forecast of its bet, whatever the numbers. Theorems A, B
and V do not: they use (E1), (E2) and the hypotheses on the record. I1, I2, II and F quantify over laws and speak of his market's forecasts only under (i); so
does G1's calibrated corollary. G3's criterion needs (i) with each message's law of the form (Fac). G4 is the tower identity and convexity: (ii).

**What (E2) gives: (i) on average over the sampled occasions.** Let $x$ be sent at infinitely many A-starts under (NE) for the endpoint families conditioned on
"A-start with $x$". By (E2) the average over those A-starts of forecast minus realised loss tends to $0$ in each endpoint coordinate. The realised vector
$(\lambda_e(p_k,y_k))_e$ is $L$ of a point law, so the average of the realised vectors is in $\mathcal L$, and the distance from the average of $\hat L_k(x)$ to
$\mathcal L$ tends to $0$. Nothing follows day by day: at $G=1$, forecasts alternating $(1,1)$ and $(0,0)$ average to $(\tfrac12,\tfrac12)$, which is $L$ of the
law of $p=1-y$ at prior $\tfrac12$, and are outside $\mathcal L$ every other day. Nothing follows for a message not sent, or for (ii).

**Target: (Coh) in the limit** (not claimed; item 218). Let $x$ be chosen at infinitely many eligible episodes $K_x$ with $\sum_{k\in K_x}\sigma_k=\infty$. (i)
$\operatorname{dist}(\hat L_k(x),\mathcal L)\to0$ as $k\to\infty$ in $K_x$. (ii) For each recorded item $I$ with finitely many values and each endpoint
coordinate, $\hat\ell_k(x)-\sum_v\hat P_k(I=v)\,\hat\ell_k(x\mid I=v)\to0$ as $k\to\infty$ in $K_x$, $\hat P_k$ being the day's price. The forms with Cesàro
averages over $K_x$ would serve the long-run statements. The identity of G3 and the inequality of G4 would then hold along $K_x$ up to an error tending to $0$;
the "if and only if" forms at tolerance zero do not pass to a limit and would be restated with a tolerance.

## 13. What is proved, and what is not

Proved here: Theorems I1, I2; Propositions II, G1 (with its corollary derived), G2, G3, G4, L, Am, F, Inv with its second form; the identity of Proposition D
and the sufficient condition for its third term to vanish in expectation; Theorem V from the merged Theorem B, REFVALUE Theorem R′ and the balance theorem, each
on paper with its own standing. **Line V: proved with the label rule, which supplies (Sep); the pooled instance of §7 shows that non-exploitation on a pooled
sample does not give its second step.** **The decomposition of §9: exact; the third term is the difference between the two readings of an occasion of pressure;
under (NI) the readings are charged alike and the guards on belief and execution bound her damage; where the pressure moves the worth of an incentive the
invariance needs no assumption.** Not proved: (NI) from any hypothesis on her; (Coh), on any day or in the limit; the weakest condition in (Sep)'s place;
membership of the class-conditioned traders of §8; anything for a generated run beyond what the merged notes have.
