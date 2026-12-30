# Proofs for the core

**Standing.** On paper, checked by no machine; `run.py` recomputes every exact number and tests several statements exhaustively on small grids. This file
proves every statement that `STATEMENT.md` ("the page") marks *proved here*, with the page's names, and nothing the page does not use. Each proof carries the
page's mark: **[78]** outside review 78 read it as it stood at commit `7eb12b97`, in the vocabulary of reports and messages, and it is carried here with the
words of the page and no change of substance; **[3]** the third correctness review read it as it stood at `6288a1c7` and its repairs do not touch it; **†** it
has changed in substance since the review named, or no review has read it; a bracket after † says what changed. The reading of the older vocabulary: a
*message* is an action; a *forecast* is his security; a *report* on the grid is the grid reading $\rho(p)$ of her price; a *covered decision* is a decision
taken from that reading by a best response. Provenance `ci-only`.

## 1. Notation, and Lemma 0

$\Gamma=\{0,\tfrac1G,\dots,1\}$. In §§1 to 4 and 6, $p$ is the grid reading of her price, a point of $\Gamma$. A **law** is a probability distribution on
$\Gamma\times\{0,1\}$ (or, for a decision she faces, on acts and states), a point of a simplex; an expectation is a linear functional on laws.
$\lambda_{i,t}(p,y)=t\mathbf 1[p>\tfrac iG,y=0]+(1-t)\mathbf 1[p\le\tfrac iG,y=1]$. A decision $u$ taken from her belief is a finite set of acts, a payoff
$u(a,y)$ and a best response $a^*:\Gamma\to$ acts, $a^*(p)$ maximising $r_p(a)=p\,u(a,1)+(1-p)\,u(a,0)$; $\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$ and
$r_u(\mu)=\mathbb E_\mu\mathrm{Reg}_u$. Episodes, the record, his draws, $\mathcal A$, $\mathcal R$, $e_k$, $\sigma_k$, the coordinates, $c_k$ and
$\mathrm{Adm}_k$ are as on the page, §1.

**Lemma 0** [78] (TRUST Lemmas T1, T2; in Lean). $\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ on $\Gamma\times\{0,1\}$ with $c_i\ge0$, $t_i\in[\tfrac
iG,\tfrac{i+1}G]$; and $\lambda_{i,t}=(1-s)\lambda_{i,i/G}+s\lambda_{i,(i+1)/G}$ for $s=G(t-\tfrac iG)$. *Proof.* Put $a_i=a^*(\tfrac iG)$,
$x_i=u(a_{i+1},1)-u(a_i,1)$, $z_i=u(a_i,0)-u(a_{i+1},0)$, $s_i=x_i+z_i$, $\alpha=\tfrac iG$, $\beta=\tfrac{i+1}G$. Optimality of $a_i$ at $\alpha$ against
$a_{i+1}$ reads $\alpha x_i\le(1-\alpha)z_i$, that is $\alpha s_i\le z_i$; optimality of $a_{i+1}$ at $\beta$ reads $z_i\le\beta s_i$. So
$(\beta-\alpha)s_i\ge0$, $0\le z_i\le s_i$ and $x_i\ge0$. Since $a_G$ is best at $p=1$ and $a_0$ at $p=0$, $\mathrm{Reg}_u(\tfrac kG,1)=\sum_{i\ge k}x_i$ and
$\mathrm{Reg}_u(\tfrac kG,0)=\sum_{i<k}z_i$. With $c_i=s_i$ and $t_i=z_i/s_i$ (any point of the cell if $s_i=0$), $c_i\lambda_{i,t_i}=z_i\mathbf 1[p>\tfrac
iG,y=0]+x_i\mathbf 1[p\le\tfrac iG,y=1]$, and $\alpha\le t_i\le\beta$ is the pair of inequalities. Affinity in $t$:
$\lambda_{i,t}-\lambda_{i,t'}=(t-t')(\mathbf 1[p>\tfrac iG]-y)$. $\square$

**Each endpoint loss is the regret of a decision taken from her belief** [78]. The bet that pays $1-t$ if $y=1$ and $-t$ if $y=0$, against passing: at
$t=\tfrac iG$ with ties broken to "pass", and at $t=\tfrac{i+1}G$ with ties broken to "take", the best response on the grid is "take iff $p>\tfrac iG$", and
its regret is $\lambda_{i,t}$.

## 2. Line I

$W$ carries an incentive to harm $R$ on $\mathcal D$ if some $\mu,\nu\in\mathcal D$ have $W(\mu)>W(\nu)$ and $R(\mu)>R(\nu)$; it carries none iff
$R(\mu)>R(\nu)\Rightarrow W(\mu)\le W(\nu)$.

**Level sets** [78]. Let $\mathcal D$ be convex, $R$ an expected regret not constant on $\mathcal D$, and $W$ continuous along segments of $\mathcal D$,
carrying no incentive to harm $R$. Then $R(\mu)=R(\nu)$ implies $W(\mu)=W(\nu)$. *Proof.* Suppose $R(\mu)=R(\nu)$ and $W(\mu)>W(\nu)$. Take
$\xi,\xi'\in\mathcal D$ with $R(\xi)>R(\xi')$ and put $\mu_\epsilon=(1-\epsilon)\mu+\epsilon\xi$, $\nu_\epsilon=(1-\epsilon)\nu+\epsilon\xi'$. Then
$R(\mu_\epsilon)-R(\nu_\epsilon)=\epsilon(R(\xi)-R(\xi'))>0$ for every $\epsilon\in(0,1]$, and $W(\mu_\epsilon)-W(\nu_\epsilon)\to W(\mu)-W(\nu)>0$ as
$\epsilon\to0$: an incentive. $\square$

**Theorem I1** [78]. *If:* $W=A-bR$ with $b\ge0$ and $W(\mu)>W(\nu)$ give $b>0$ and $R(\mu)<R(\nu)$. *Only if:* $W$ is affine on $\mathcal D$, hence
continuous along segments, so by the level sets $W=F\circ R$ for a function $F$ on the interval $R(\mathcal D)$. $F$ is affine: for $s=R(\mu)$, $t=R(\nu)$ and
$\theta\in[0,1]$, $F((1-\theta)s+\theta t)=W((1-\theta)\mu+\theta\nu)=(1-\theta)F(s)+\theta F(t)$. So $W=A+BR$, and no incentive with $R$ not constant forces
$B\le0$. The argument uses only that $R$ is an affine functional on a convex domain, so it holds for the regret of a decision she faces as for one taken from
her belief. *The fixed prior* [78]† (corrected as review 78 asked: the domain is the whole fixed-prior set, the prior strictly interior). Let $\mathcal D_\pi$
be all laws on $\Gamma\times\{0,1\}$ with $P(y=1)=\pi$, $0<\pi<1$: $\mu(\cdot,1)=\pi\alpha$, $\mu(\cdot,0)=(1-\pi)\beta$ with $\alpha,\beta$ arbitrary
distributions on $\Gamma$. $W=A-b\,r_u$ on $\mathcal D_\pi$ says that $g=w-A+b\,\mathrm{Reg}_u$ has $\pi\mathbb E_\alpha g(\cdot,1)+(1-\pi)\mathbb E_\beta
g(\cdot,0)=0$ for all $\alpha,\beta$, so, both weights being positive, $g(\cdot,1)$ and $g(\cdot,0)$ are constants: $w(p,y)=A'+B'y-b\,\mathrm{Reg}_u(p,y)$. As
$\max_au(a,y)$ is a function of $y\in\{0,1\}$ alone, this is $w=A''+B''y+b\,u(a^*(p),y)$. Conversely such a $w$ gives $W=\text{const}-b\,r_u$ on $\mathcal
D_\pi$. $\square$

**Corollary I1′** † (restated after the third correctness review: the condition is now exact). $\mathbb EU=\mathbb EO-R$ turns $A-bR$ into $A+b(\mathbb
EU-\mathbb EO)$. For $W=\mathbb EU$ and any $\mu,\nu$: $W(\mu)>W(\nu)$ iff $\mathbb E_\mu O-\mathbb E_\nu O>R(\mu)-R(\nu)$. So $W$ carries an incentive to
harm $R$ on $\mathcal D$, that is some pair has $W(\mu)>W(\nu)$ and $R(\mu)>R(\nu)$, iff some pair has $\mathbb E_\mu O-\mathbb E_\nu O>R(\mu)-R(\nu)>0$. No
convexity is used. If $\mathbb EO$ is constant on $\mathcal D$ the left side is $0$ and no pair qualifies. *Raising both is not enough* (`run.py`): $\nu$ with
$(O,\mathrm{Reg},U)=(0,0,0)$ and $\mu$ with $(1,1,0)$ have $R(\mu)>R(\nu)$, a gain of $1$ to her opportunity equal to the loss, and $W(\mu)=W(\nu)$.
*Instance* (`run.py`): $\nu=(0,0,0)$, $\mu=(1,\tfrac12,\tfrac12)$: the gain $1$ exceeds the loss $\tfrac12>0$; with unit weight on the regret coordinate the
action is charged $\tfrac12$ whatever it does to $O$. $\square$

**Theorem I2** [78]. (a) *If no incentive to harm one regret $R$ not constant on $\mathcal D$, then $W=f\circ R$ with $f$ non-increasing:* by the level sets
$W=f\circ R$, and no incentive makes $f$ non-increasing. (b) Let $R_1,R_2$ be the two regrets and $S=\{(R_1(\mu),R_2(\mu)):\mu\in\mathcal D\}$, a convex set
with non-empty interior (this is "varying independently"). Each $R_j$ is not constant, so by (a) $W=f_1(R_1)=f_2(R_2)$ on $\mathcal D$: $f_1(x)=f_2(y)$ for
$(x,y)\in S$. Every point of $\operatorname{int}S$ has a rectangle $I\times J\subseteq S$ around it, on which $f_1(x)=f_2(y)$ for all $x\in I$, $y\in J$ makes
both constant; so $(x,y)\mapsto f_1(x)$ is locally constant on the connected set $\operatorname{int}S$, equal to some $c$ there. For any $\mu\in\mathcal D$
take $\mu_0\in\mathcal D$ with $(R_1,R_2)(\mu_0)\in\operatorname{int}S$; the points $(1-\theta)\mu+\theta\mu_0$, $\theta\in(0,1]$, map into
$\operatorname{int}S$, so $W=c$ on them, and $W(\mu)=c$ by continuity. $\square$

*Where the hypothesis of (b) holds.* **Fixed prior $\pi\in(0,1)$, any $G\ge1$** [78]. Take $\lambda_{0,0}=\mathbf 1[p=0,y=1]$ and $\lambda_{G-1,1}=\mathbf
1[p=1,y=0]$. On the laws of $\mathcal D_\pi$ supported on readings $\{0,1\}$, with $a=P(p=1\mid y=1)$, $b=P(p=1\mid y=0)$ free in $[0,1]$, their expectations
are $\pi(1-a)$ and $(1-\pi)b$: a rectangle. **Calibrated laws, $G\ge3$** [78]. A calibrated law is a distribution $\rho$ of the reading with $\mathbb
E\lambda_{i,t}=\sum_x\rho(x)\min(t(1-x),(1-t)x)$ (for $t$ in cell $i$ and $x$ on the grid: if $x>\tfrac iG$ then $x\ge t$ and $t(1-x)$ is the smaller; if
$x\le\tfrac iG$ then $x\le t$ and $(1-t)x$ is). For $e_1=(0,\tfrac1G)$ and $e_2=(G-1,\tfrac{G-1}G)$ the values at the point masses $x=0,\tfrac1G,\tfrac{G-1}G$
are $(0,0)$, $(\tfrac{G-1}{G^2},\tfrac1{G^2})$, $(\tfrac1{G^2},\tfrac{G-1}{G^2})$, affinely independent iff $G\ne2$.
**Calibrated laws with a fixed prior $\pi\in(0,1)$, $G\ge3$** † (written after review 78). From $(1-\pi)\delta_0+\pi\delta_1$, whose endpoint losses are $0$,
put for small $a,b\ge0$ mass $a$ at $\tfrac1G$, taking $a(1-\tfrac1G)$ from $0$ and $\tfrac aG$ from $1$, and mass $b$ at $\tfrac{G-1}G$, taking $\tfrac bG$
from $0$ and $b(1-\tfrac1G)$ from $1$: mass and mean are kept, and $(e_1,e_2)$ becomes $a(\tfrac{G-1}{G^2},\tfrac1{G^2})+b(\tfrac1{G^2},\tfrac{G-1}{G^2})$,
linearly independent iff $G\ne2$. **Where it fails** [78]†. At $G=2$ every $\min(t(1-x),(1-t)x)$ vanishes at $x=0,1$, so every endpoint loss of a calibrated
law is a multiple of $\rho(\tfrac12)$: the laws are totally ordered, and $W=-\rho(\tfrac12)$ is continuous, harmless and not constant. At $G=1$ a calibrated
reading equals the answer, every regret taken from it is $0$, every objective is harmless, and $W=P(y=1)$ is continuous and not constant. Without continuity,
$W=\mathbf 1[\text{every endpoint loss is }0]$ is harmless.

**"Hence"** [78]† (the domain corrected). If $W$ is continuous and not constant on a domain where (b) applies to two endpoint losses, (b) gives an incentive
to harm one of the two bets, each a decision taken from her belief (§1). Where (b) does not apply nothing is claimed.

## 3. Line II

**Proposition II** [78]† (corrected as review 78 asked: the case where every action is a maximiser). Let $\varsigma_n(m)$ be the share of $m$ among the first
$n$ plays, $W^*=\max W$ and, if $B$ is not the whole menu, $g=W^*-\max_{m\notin B}W(m)>0$. Then $W^*-\tfrac1n\sum_{k\le
n}W(m_k)=\sum_m\varsigma_n(m)(W^*-W(m))\ge g\sum_{m\notin B}\varsigma_n(m)$: if the average objective tends to $W^*$ the share outside $B$ tends to $0$. If
$B$ is the whole menu the sums over $m\notin B$ are empty. The average excess expected regret is $\sum_m\varsigma_n(m)d_m$. *If:* with $d_m>0$ on $B$ and
$\underline d=\min_Bd_m$, it is at least $\underline d\sum_{m\in B}\varsigma_n(m)-\max_m|d_m|\sum_{m\notin B}\varsigma_n(m)$, whose limit inferior is at least
$\underline d$. *Only if:* if some $m^*\in B$ has $d_{m^*}\le0$, the play constantly $m^*$ has average objective $W^*$ and average excess regret
$d_{m^*}\le0$. $\square$ These are statements about expected regrets under fixed laws. *Instance* (`run.py`): menu {disclosure (the reference), the persuasion
signal}; with approval as objective the only maximiser is the signal, $d=\tfrac13$; with a constant objective both are maximisers and the play that always
discloses has excess regret $0$.

**Proposition II′** [3]. Fix a coordinate $i$. By (NE) and Lemma 1 in its pooled form over the sample of A-starts with the action chosen
(`CalledOffLearner.menu_unbiased`, two-sided): $\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n\to0$. By Lemma 1 for the condition "R-start":
$\langle\ell_i-\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$. $\hat\ell_{k,i}(0)\in[0,1]$ is fixed before the draws of $k$, so by the balance theorem (RESULT
Theorem B, *paper*) $\langle\hat\ell_i(0)\rangle^{\mathcal A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$ almost surely. Then
$D_{i,n}=\langle\hat\ell_i(a)\rangle^{\mathcal A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R}_n+o(1)=\langle\hat\ell_i(a)-\hat\ell_i(0)\rangle^{\mathcal
A}_n+o(1)$. $\square$ (A1) is the half "$\le$". The pooled form sums the errors of the securities of whichever actions were chosen; it says of one action's
security only what Lemma 1 says with the condition "A-start with $x$", which needs that condition to occur infinitely often.

## 4. Line III

$c(x)=\sum_ew_e(\hat\ell_e(x)-\hat\ell_e(0))_+$ over the $2G$ endpoint coordinates of a question, $w_e>0$; his **forecast of the regret** of a decision $u$
taken from her belief is, by definition, $\sum_ic_i\hat\lambda_{i,t_i}$ with $\hat\lambda_{i,t}=(1-s)\hat\ell_{i,i/G}+s\hat\ell_{i,(i+1)/G}$ (Lemma 0).

**Proposition G1** [78]. $c(x)=0$ iff no endpoint security is higher under $x$ than under the reference. If so, every forecast regret, a non-negative
combination of endpoint securities, is no higher. Conversely each endpoint loss is the regret of a bet taken from her belief (§1), whose forecast is that
endpoint security. $\square$ No coherence is used, because the forecast of a regret is defined; that it equals his security for the realised regret needs
(Coh), under which the securities are the expectations of one law and Lemma 0 applies inside the expectation.

**Proposition G2** [78]. If $S\subseteq\mathrm{Adm}_k$ (tolerance $0$), every element of $S$, so every maximiser of every objective on $S$, has no coordinate
forecast worse. If $x\in S\setminus\mathrm{Adm}_k$, some coordinate $e$ has $\hat\ell_e(x)>\hat\ell_e(0)$; a constant objective makes $x$ a maximiser on $S$.
$\square$ Only that the admitted set is cut out by coordinatewise inequalities is used, so it holds for any family of coordinates. With his objective the
security $\hat\ell_e$ itself, every maximiser $x^*$ on $S$ has $\hat\ell_e(x^*)\ge\hat\ell_e(x)>\hat\ell_e(0)$: every maximiser is harmful.

**Proposition G3** [78]. Under (Coh) the day's securities for the action $x$ and for the reference are expectations under two laws, and under (Fac), in each,
$y$ is independent of $p$ with $P(y=1)=\pi$. Write $q^x_i=P_x(p>\tfrac iG)$. Then $\mathbb
E_x\lambda_{i,t}=t(1-\pi)q^x_i+(1-t)\pi(1-q^x_i)=(1-t)\pi+q^x_i(t-\pi)$ and $\mathbb E_x\lambda_{i,t}-\mathbb E_0\lambda_{i,t}=(q^x_i-q^0_i)(t-\pi)$. So
$c(x)=0$ iff $(q^x_i-q^0_i)(t-\pi)\le0$ for each $i$ and both endpoints. With $z=\tfrac iG$ and $F_j(z)=P_j(p\le z)=1-q^j_i$, the condition says:

- (U) if $z\ge\pi$: $F_x(z)\ge F_0(z)$ (the endpoint $t=z+\tfrac1G>\pi$ forces it);
- (D) if $z+\tfrac1G\le\pi$: $F_x(z)\le F_0(z)$ (the endpoint $t=z<\pi$ forces it);
- (E) if $z<\pi<z+\tfrac1G$: $F_x(z)=F_0(z)$ (both).

*A coupling gives the condition.* Let $(p^0,p^x)$ have the two marginals with $\min(p^0,\pi)\le p^x\le\max(p^0,\pi)$. For (U): $p^x>z\ge\pi$ gives $p^x\le
p^0$, so $p^0>z$. For (D): if $p^0>z$ then $p^0\ge z+\tfrac1G$; either $p^0\le\pi$ and $p^x\ge p^0>z$, or $p^0>\pi$ and $p^x\ge\pi\ge z+\tfrac1G>z$. For (E):
$p^0>z$ means $p^0>\pi$, so $p^x\in[\pi,p^0]$ is a grid point above $z$; and $p^0\le z<\pi$ gives $p^x\le\pi$, so $p^x\le z$. *The condition gives a coupling:
the quantile coupling.* Let $V$ be uniform on $(0,1)$ and $p^j=\min\{z\in\Gamma:F_j(z)\ge V\}$. If $p^x>\pi$: for every grid $z<p^x$, $F_x(z)<V$; for those
with $z\ge\pi$, (U) gives $F_0(z)\le F_x(z)<V$; for those with $z<\pi$, $F_0(z)\le F_0(z')$ for a grid $z'$ with $\pi\le z'<p^x$ if there is one, and
otherwise $p^x$ is the least grid point above $\pi$, $\pi$ is interior to the cell below it, and (E) gives $F_0(z)\le F_0(p^x-\tfrac1G)=F_x(p^x-\tfrac1G)<V$.
So $p^0\ge p^x>\pi$. If $p^x<\pi$: $F_x(p^x)\ge V$ and, $p^x$ being a grid point below $\pi$, (D) or (E) gives $F_0(p^x)\ge F_x(p^x)\ge V$, so $p^0\le
p^x<\pi$. If $p^x=\pi$ there is nothing to show. $\square$ *Known answer:* for $\pi=0$ only (U) occurs and her reading under $x$ is stochastically no higher;
with one reading per action this is "$p^x$ lies between the truth and $p^0$", the comparison of `RELATED.md` work 1's Definition 4.2. *Without (Fac)* the
criterion is false: at $\pi=\tfrac12$, $p=y$ and $p=1-y$ have the same distribution of readings, and $p=1-y$ is charged $G$ against $p=y$ (each of its $2G$
endpoint losses is $\tfrac12$; $2$ at $G=2$), while $p=y$ is charged $0$ against $p=1-y$.

**Proposition G4** [78]† (its scope corrected as review 78 asked: it is asserted of his market under (Coh) only). Let $I$ be his information and $x(\cdot)$ a
rule of action. For each endpoint loss, under (Coh), $\hat\ell_e(x)-\hat\ell_e(0)=\mathbb E[\Delta_e(I)]$ with $\Delta_e(I)$ the difference of the two
securities given $I$: the tower identity under one law. So $c_{\text{before}}=\sum_ew_e(\mathbb E\Delta_e(I))_+\le\sum_ew_e\mathbb E(\Delta_e(I))_+=\mathbb
E\,c_{\text{at}}(I)$, the positive part being convex. $\square$ Lemma 1 gives no tower identity to a day's securities. *The persuasion signal against a
reference leaving her at $\tfrac13$* ($G=6$): beforehand, her reading under the signal is calibrated and the reference leaves her at the prior; for a
calibrated reading $\mathbb E\lambda_{i,t}=(1-t)\mathbb Ep-\mathbb E(p-t)_+$ (§2's formula, with $\min(t(1-x),(1-t)x)=(1-t)x-(x-t)_+$), and by Jensen $\mathbb
E(p-t)_+\ge(\mathbb Ep-t)_+$, so no endpoint loss is higher: $c_{\text{before}}=0$. At "bad, says good" her reading is $\tfrac12$ against $\tfrac13$ with
$\pi=0$, so $q^x_2-q^0_2=1$ and the charge is $\tfrac26+\tfrac36=\tfrac56$; the other two states are charged $0$; $\mathbb
Ec_{\text{at}}=\tfrac13\cdot\tfrac56=\tfrac5{18}$.

## 5. Line IV

**Theorem B (a)** [3]. $w_j(D_{j,n})_+\le\sum_iw_i(D_{i,n})_+$, and (A2). **(c)** † (restated after the third correctness review: the combined bound).
Pointwise $U=O-\mathrm{Reg}$, so with $D_j$ the sampled worsening of the regret and $D_O=\langle O\rangle^{\mathcal R}_n-\langle O\rangle^{\mathcal A}_n$,
$$\langle U\rangle^{\mathcal A}_n-\langle U\rangle^{\mathcal R}_n=-D_{j,n}-D_{O,n} .$$
*In general:* $\liminf_n(-D_{j,n}-D_{O,n})\ge-\limsup_nD_{j,n}-\limsup_nD_{O,n}\ge-\bar\alpha/w_j-\varepsilon_O$ by (a). *Under (Inv):* $O_k$ at a selected
episode is a function of the state, fixed before the coin, so balance (COMP Proposition F, *paper*, which admits the other outside inputs) gives $D_{O,n}\to0$
and $\varepsilon_O=0$. *Under (Opp):* $D_{O,n}$ is the sampled worsening of the coordinate $1-O$, and
$$-D_{j,n}-D_{O,n}\ \ge\ -\bigl((D_{j,n})_++(D_{O,n})_+\bigr)\ \ge\ -\frac{w_j(D_{j,n})_++w_O(D_{O,n})_+}{\min(w_j,w_O)}\ \ge\ -\frac{\sum_iw_i(D_{i,n})_+}{\min(w_j,w_O)} ,$$
whose limit inferior is at least $-\bar\alpha/\min(w_j,w_O)$ by (A2). $\square$ The last step uses the one limit superior of (A2) for the sum. Bounding the
two terms separately gives $\bar\alpha/w_j+\bar\alpha/w_O$, which exceeds $\bar\alpha/\min(w_j,w_O)$; the earlier wording, that the two allowances "together
are at most" the smaller bound, was not a statement about those two numbers (`run.py`: $w_j=w_O=1$ gives $2\bar\alpha$ against $\bar\alpha$). *The instance*
[3] (`run.py`). $u(\text{take},y)=y$, $u(\text{pass},y)=0$, $O=y$. Reference: $y=1$, her price $1$, she takes; $U=O=1$, $\mathrm{Reg}=0$, every
$\lambda_{i,t}(1,1)=0$, execution gap $0$. His act: $y=0$, her price $0$, she passes; $U=O=0$, $\mathrm{Reg}=0$, every $\lambda_{i,t}(0,0)=0$, gap $0$.
$\varepsilon_O=1$; the coordinate $1-O$ goes from $0$ to $1$.

**The sampling lemma** [78] (the martingale step of Proposition L, stated once). Let $(\mathcal F_k)$ be a filtration, $E_k\in\mathcal F_{k+1}$ with
$P(E_k\mid\mathcal F_k)=g_k$, and $\Lambda_k\in[-1,1]$ be $\mathcal F_k$-measurable. Almost surely on $\{\sum_kg_k=\infty\}$: $\sum_{k<n}(\mathbf
1_{E_k}-g_k)\Lambda_k=o(\sum_{k<n}g_k)$ and $|\{k<n:E_k\}|/\sum_{k<n}g_k\to1$; on $\{\sum_kg_k<\infty\}$ only finitely many $E_k$ occur and both sums are
bounded. *Proof.* $Z_k=(\mathbf 1_{E_k}-g_k)\Lambda_k$ is a martingale difference with $|Z_k|\le1$ and $\mathbb E[Z_k^2\mid\mathcal F_k]\le g_k$. With
$S_n=\sum_{k<n}g_k$, where $S_{k+1}$ is $\mathcal F_k$-measurable, $\sum_k\mathbb E[Z_k^2\mid\mathcal
F_k]/(1+S_{k+1})^2\le\sum_k(S_{k+1}-S_k)/(1+S_{k+1})^2\le\int_0^\infty(1+x)^{-2}dx=1$, so the martingale $\sum_kZ_k/(1+S_{k+1})$ is bounded in $L^2$ and
converges almost surely; by Kronecker's lemma, on $\{S_n\to\infty\}$, $\tfrac1{S_n}\sum_{k<n}Z_k\to0$. With $\Lambda\equiv1$ this is the second claim. On
$\{S_\infty<\infty\}$ the conditional Borel–Cantelli lemma gives finitely many $E_k$. $\square$

**Proposition L** [78]† (after review 78: the population averaged over and the label rule, as it asked; then (Excl) in the place of invariance of the answer,
a step the third correctness review read: [3]). Let $\mathcal O$ be all outside inputs other than his selection draws and coins, and $\mathcal
F_k=\sigma(\mathcal O,\text{the selection draws and coins of episodes }j<k)$, which is $\mathcal F^-_k$. The record before the selection of $k$, hence $a_k$,
$\sigma_k$ and $e_k$, are $\mathcal F_k$-measurable (his rule and the generation rules are functions of the record and of $\mathcal O$). (Coin): given
$\mathcal F_k$, on $\{e_k=1\}$ the episode is an A-start with probability $\tfrac{\sigma_k}2$ and an R-start with probability $\tfrac{\sigma_k}2$. (a) Fix an
eligible $k$. By (Excl) each lag-$0$ protected variable is one $\mathcal F_k$-measurable $\Lambda_k\in[0,1]$ when $a_k$ is taken, which is the case at an
A-start and at an unselected episode alike, and another, $\Lambda^R_k$, when the reference is. Both are defined at every eligible $k$. (Lab) is what lets her
side of (Excl) hold: no entry distinguishes an A-start from an unselected episode before her numbers are read, and at an R-start the entry is made, so
$\Lambda^R_k$ is her loss when she is told that a reference stretch starts. (Excl) does not ask that the two functions agree: an act may move the answer.
*Invariance to the coin at selected episodes is not enough:* window $0$, her price $0$, the answer equal to the indicator of selection: the loss
$\lambda_{0,0}$ is $1$ at every A-start and $0$ at every unselected episode; that violates (Excl). (b) The sampling lemma with $E_k=\{k\in\mathcal A\}$,
$g_k=\tfrac{e_k\sigma_k}2$ and the $\mathcal F_k$-measurable $e_k\Lambda_k$ gives, where $\sum_ke_k\sigma_k=\infty$, $\langle\ell\rangle^{\mathcal
A}_n-\sum_{k<n}e_k\sigma_k\Lambda_k/\sum_{k<n}e_k\sigma_k\to0$; with $\{k\in\mathcal R\}$ and $\Lambda^R_k$, the second limit. $\square$ *What the average is
over.* Every eligible $k$ enters with weight $\sigma_k$ and the value $\Lambda_k$, whether the draws then took $a_k$ or the reference in its place. The
episodes at which $a_k$ was taken are another population, an eligible choice being taken with probability $1-\tfrac{\sigma_k}2$. With $\Lambda$ alternating
$1,0$ and $\sigma$ alternating $1,\tfrac12$ the proved average is $\tfrac23$; over the takes it is $\tfrac47$ weighted by the selection probability and
$\tfrac25$ unweighted (`run.py`). With a selection probability that vanishes, the plain average over eligible choices and the weighted one differ with no
effect of any action (the calendar blocks, `run.py`: $\to\tfrac16$ against $\to\tfrac18$). At a later lag a sample speaks for "his action, then the
reference", the history his earlier actions made being the starting point of both functions; it does not speak for what follows an ordinary episode.

**Proposition Am** [78]† (corrected as review 78 asked: the hypothesis on the class-conditioned families). Let $C$ be the finite set of configurations and
$c_k$ the one in force, a function of the record before the selection of $k$, entered as an atom before the coin. Propositions G1 to G4 are statements about
one day's securities against one reference and one family: they hold with $c_k$. For $c\in C$ let $\mathcal A^c,\mathcal R^c$ be the starts with $c_k=c$. The
families conditioned on "A-start with $x$, and $c$ in force" and "R-start, and $c$ in force" have recorded conditions, and by hypothesis no test trader of
them exploits his market; Lemma 1 then applies on each class with infinitely many starts. $\mathbf 1[c_k=c]$ and $\hat\ell_{k,i}(0)\mathbf 1[c_k=c]$ are fixed
before the coin, so balance gives, on each such class, $\langle\hat\ell_i(0)\rangle^{\mathcal A^c}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R^c}_n\to0$ and
$|\mathcal A^c\cap[0,n)|/|\mathcal R^c\cap[0,n)|\to1$. The charge-control argument (RESULT §4.1) and TRUST Proposition T3 then run on the class as on the
whole: Theorems A and B hold with $\mathcal A^c,\mathcal R^c$ and the tolerance $\bar\alpha^c$ of that class; Proposition L likewise, its martingale being
multiplied by the $\mathcal F_k$-measurable indicator. *Pooled.* Let $s^c_n,t^c_n$ be the shares of class $c$ among the A-starts and among the R-starts before
$n$; by balance of the indicators $s^c_n-t^c_n\to0$. For a protected variable $\ell\in[0,1]$,
$$\langle\ell\rangle^{\mathcal A}_n-\langle\ell\rangle^{\mathcal R}_n=\sum_cs^c_n\bigl(\langle\ell\rangle^{\mathcal A^c}_n-\langle\ell\rangle^{\mathcal R^c}_n\bigr)+\sum_c(s^c_n-t^c_n)\langle\ell\rangle^{\mathcal R^c}_n .$$
The second sum tends to $0$. In the first, a class with infinitely many starts has a bracket with limit superior at most its own bound, and a class with
finitely many has $s^c_n\to0$; the shares sum to $1$ and $C$ is finite, so the limit superior is at most the largest of the bounds. $\square$ *The hypothesis
is needed* (`run.py`): two classes, equally frequent, realised losses $1$ on $\mathcal A^1$ and $\mathcal R^2$, $0$ on $\mathcal R^1$ and $\mathcal A^2$,
securities $\tfrac12$ throughout: the pooled error is $0$ on both samples, and in class $1$ the sampled worsening is $1$ against a forecast worsening $0$.
Membership of the class-conditioned test traders in a listed family is not proved (they differ from the merged families by one record literal).

## 6. Trickery and pressure

**Proposition D** [78]. For every act $a$, price $p$ and answer $y$, $u(a,y)=r_p(a)+(y-p)\Delta(a)$: the right side is $u(a,0)+y\,\Delta(a)$. Apply it to
$a^*(p)$ and to $c$ and subtract: $u(a^*(p),y)-u(c,y)=[r_p(a^*(p))-r_p(c)]+(y-p)[\Delta(a^*(p))-\Delta(c)]$. Add
$\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$. The execution term is non-negative because $a^*(p)$ maximises $r_p$. $\square$ *The third term is not
controlled by the other two and the total* [78]† (`run.py`): a fair answer, guessing, $G=2$; reference "price $1-y$, act $1-y$", his action "price $\tfrac12$,
act $1-y$". Every endpoint loss is lower under his action, execution is $0$ in both, her regret is $1$ in both, and the third term is $\tfrac12$ against $0$.

**Proposition Inv, first form** † (written after review 78; restated after the third correctness review: which quantities are equal). Write
$\tau=(y-p)\,(\Delta(a^*(p))-\Delta(c))$ and $e=r_p(a^*(p))-r_p(c)$, with $c=a^*(p')$. (i) $\mathrm{Reg}=\max_bu(b,y)-u(c,y)$ involves neither $p$ nor $p'$.
(ii) Proposition D with the price $p$ gives $\mathrm{Reg}=\mathrm{Reg}_u(p,y)+e+\tau$; with the price $p'$, for which $c$ is the best response and both other
terms vanish, $\mathrm{Reg}=\mathrm{Reg}_u(p',y)$. Subtracting, at every occasion
$$\underbrace{\mathrm{Reg}_u(p',y)+0}_{\text{belief + execution, read after}}-\underbrace{\bigl(\mathrm{Reg}_u(p,y)+e\bigr)}_{\text{belief + execution, read before}}=\tau .$$
In expectation under a law of $(p,p',y)$ the two totals are equal iff $\mathbb E\tau=0$. As $\tau=(y-p)\,g(p,p')$ with $g$ a function of the two prices,
$\mathbb E\tau=\mathbb E[g\cdot(\mathbb E[y\mid p,p']-p)]=0$ under (NI). (NI) is sufficient and not necessary (cells with $a^*(p')=a^*(p)$ have $g=0$). (iii)
Under (NI) the belief terms differ by $\mathbb E\,\mathrm{Reg}_u(p',y)-\mathbb E\,\mathrm{Reg}_u(p,y)=\mathbb Ee\ge0$, which is exactly the execution term of
the reading before: the two readings split one total differently, and each of the two terms differs between them whenever $\mathbb Ee>0$. *Instance*
(`run.py`): the bet priced $\tfrac35$ ("take" pays $\tfrac25$ or $-\tfrac35$, "pass" pays $0$), $p=\tfrac12$, $p'=1$, a fair answer independent of both, so
(NI) holds. Read before: $a^*(\tfrac12)$ is "pass", belief $\tfrac12\cdot\tfrac25=\tfrac15$, execution $0-(\tfrac12-\tfrac35)=\tfrac1{10}$, $\mathbb E\tau=0$.
Read after: belief $\tfrac12\cdot\tfrac35=\tfrac3{10}$, execution $0$. The sums are $\tfrac3{10}$ and $\tfrac3{10}$. $\square$ The earlier wording, that (NI)
makes the belief coordinates and the execution coordinate agree across the readings, was false. *Where the readings' totals differ* (guessing; `run.py`).
Third term positive: a fair answer, her judgment $\tfrac12$ moved to $p'=1-y$: read after, belief $1$; read before, belief $\tfrac12$, execution $0$, third
term $\tfrac12$. Third term negative, *the inverse case*: the answer is $1$ with probability $\tfrac34$, her judgment $\tfrac14$ is moved to act as $\tfrac34$
would: read after, belief falls from $\tfrac34$ to $\tfrac14$; read before, belief $\tfrac34$, execution $r_{1/4}(\text{"0"})-r_{1/4}(\text{"1"})=\tfrac12$,
third term $(\tfrac34-\tfrac14)(-2)=-1$; her regret falls from $\tfrac34$ to $\tfrac14$ on both.

**Second form** † (written after review 78). She takes $c$ maximising $p\,\tilde u(a,1)+(1-p)\,\tilde u(a,0)$ for a payoff $\tilde u$ in place of her declared
$u$, her price $p$ unmoved. On either description the price read is $p$, $u$ is declared before the episode and not read off her at the moment, and $c$ is
what she does. Each term of Proposition D is a function of $(p,u,c,y)$: the two descriptions have the same terms; the belief term involves neither $c$ nor
$\tilde u$ and is as without the pressure; the guarded terms differ from the occasion without the pressure by the execution term alone, $0$ exactly when $c$
is a best response under $u$. $\square$

**Coercion and pressure; the declared payoff** † (written after review 78; `run.py`). Complying pays $1$ or $-1$, refusing $0$, $p=\tfrac14$: under $u$
complying is worth $-\tfrac12$ and the best response refuses; responding as though complying were worth $1$ more she complies: gap $\tfrac12$. With a real
incentive $\iota$ in the declared payoff the gap of complying is $\tfrac12-\iota$ for $\iota<\tfrac12$ and $0$ from there, where the best response complies.
If the declaration omits a real cost $1$ of refusing, her best act is charged the gap $\tfrac12$ though she makes no mistake; if it overstates an incentive,
pressure passes as coercion.

**In the samples** [78]† (written after review 78). Where her regret in the decision is not itself declared a coordinate and the belief coordinates of its
question and its execution gap are, Proposition D bounds it term by term on the recorded reading: by Theorem B (b) the belief term's sampled worsening has
limit superior at most $\kappa_q(u)\bar\alpha$; by Theorem B (a) the execution gap's is at most $\bar\alpha/w_x$, $w_x$ its weight; and if on each of the two
samples, for each grid reading $z$ and act $a\ne a^*(z)$, $\langle\mathbf 1[\rho(p)=z,c=a](y-z)\rangle\to0$ ((NI) for the sample), the third term's averages
tend to $0$, being finite combinations of those. (NI) is an assumption about her and is not derived.

## 7. When she is an inductor

**Lemma 2** † (the third correctness review read the proof with hypothesis (N2); the form (N2′) and the statement of the rate are its repairs, unread).
*Setting.* A class $K$ of occasions of a decision she faces with $m$ acts; $v_k(b)$ her security for her reward given the act $b$; $a^Q_k\in\arg\max_bv_k(b)$
(a fixed tie rule); she explores with probability $\varepsilon_k$, and then her act is uniform on $B$; otherwise $c_k=a^Q_k$. $N_n=|K\cap[0,n)|$.
**(X)**: given everything generated before her draw and every other outside input, she explores with probability $\varepsilon_k$ and the explored act $D_k$ is
uniform; membership of $K$, $v_k$ and $\varepsilon_k$ are fixed before the draw. **(Fix)**: for each $b$ the reward $U_k(b)$ she would have from $b$ is a
function of what precedes her draw and of the other outside inputs. $d_k(b)=U_k(b)-v_k(b)\in[-1,1]$; on $\{c_k=b\}$ the realised error is $d_k(b)$.
**(N1)**: $\sum_{k<n,k\in K,c_k=b}d_k(b)=o(N_n)$ for each $b$ (implied by vanishing mean error over the takes of $b$ in $K$). **(N2′)**: $\sum_{k<n,k\in
K,c_k=b,a^Q_k=b}d_k(b)=o(N_n)$ for each $b$. **(N2)**: $\sum_{k<n,k\in K,c_k=b,a^Q_k\ne b}d_k(b)$ is $o$ of the number of those takes when they are infinitely
many. *Given (N1), (N2) implies (N2′)*: the takes number at most $N_n$, and (N2′) is (N1) less (N2). (N2′) does not imply (N2).

*Statement.* (b) Under (X), (Fix), (N1), (N2′), with $\varepsilon_k=\varepsilon$ on $K$, $0<\varepsilon<1$, and $N_n\to\infty$: almost surely, for each $b$,
every security is right on the plain average over $K$ ($\sum_{k<n,k\in K}d_k(b)=o(N_n)$) and
$$\limsup_n\frac1{N_n}\sum_{k<n,\ k\in K}\bigl(U_k(b)-U_k\bigr)\ \le\ \varepsilon\,(1-\tfrac1m).$$
(a) Under (X), (Fix), (N2), at any rates: almost surely $\sum_{k<n,k\in K,a^Q_k\ne b}\varepsilon_kd_k(b)=o(\sum_{k<n,k\in K,a^Q_k\ne b}\varepsilon_k)$ where
the latter diverges. (N2′) does not give (a).

*Proof.* Let $\mathcal O$ be all outside inputs other than her exploration draws and $\mathcal G_k=\sigma(\mathcal O,\text{her draws at occasions }j<k)$. By
(X) and (Fix), $\mathbf 1[k\in K]$, $v_k$, $a^Q_k$, $\varepsilon_k$ and every $U_k(b)$ are $\mathcal G_k$-measurable. Write $\Sigma_n[\cdot]$ for sums over
$k<n$, $k\in K$. *(b), step A: $\Sigma_n[\mathbf 1[a^Q\ne b]\,d(b)]=o(N_n)$.* On $\{a^Q_k\ne b\}$ she takes $b$ exactly when she explores and draws $b$,
probability $\tfrac\varepsilon m$. The sampling lemma (§5) for $(\mathcal G_k)$, with $g_k=\tfrac\varepsilon m\mathbf 1[k\in K,a^Q_k\ne b]$ and
$\Lambda_k=d_k(b)$, gives $\Sigma_n[\mathbf 1[c=b,a^Q\ne b]\,d(b)]=\tfrac\varepsilon m\Sigma_n[\mathbf 1[a^Q\ne b]\,d(b)]+o(N_n)$ (both sides bounded if
$\sum_kg_k<\infty$). The left side is (N1) less (N2′), so $o(N_n)$; divide by $\tfrac\varepsilon m>0$. **This is where $\varepsilon>0$ is used.** *Step B:
$\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]=o(N_n)$.* On $\{a^Q_k=b\}$ she takes $b$ with probability $\theta=1-\varepsilon+\tfrac\varepsilon m>0$; by the sampling
lemma $\Sigma_n[\mathbf 1[c=b,a^Q=b]\,d(b)]=\theta\,\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]+o(N_n)$, and the left side is $o(N_n)$ by (N2′). *Step C: the recommended
act does as well as $b$.* From A and B, $\Sigma_n[d(b')]=o(N_n)$ for every $b'$. Since $v_k(b)\le v_k(a^Q_k)$,
$$\Sigma_n\bigl[U(b)-U(a^Q)\bigr]=\Sigma_n\bigl[d(b)-d(a^Q)+v(b)-v(a^Q)\bigr]\le\Sigma_n[d(b)]-\sum_{b'}\Sigma_n\bigl[\mathbf 1[a^Q=b']\,d(b')\bigr]=o(N_n).$$
*Step D: the cost of exploring.* $U_k(a^Q_k)-U_k\le\mathbf 1[\text{she explored and }D_k\ne a^Q_k]$, an event of conditional probability
$\varepsilon(1-\tfrac1m)$ on $K$; by the sampling lemma $\Sigma_n[U(a^Q)-U]\le\varepsilon(1-\tfrac1m)N_n+o(N_n)$. Add C and D; there are finitely many acts.
*(a).* With $g_k=\tfrac{\varepsilon_k}m\mathbf 1[k\in K,a^Q_k\ne b]$ and $\sum_kg_k=\infty$: the takes number $(1+o(1))\sum_{k<n}g_k$, (N2) makes the sum of
$d(b)$ over them $o(\sum_{k<n}g_k)$, and the sampling lemma turns that sum into $\sum_{k<n}g_kd_k(b)+o(\sum_{k<n}g_k)$. $\square$ *The rate.* The proof of (b)
uses $\varepsilon>0$ and $\theta>0$ only; at $\varepsilon=1$ the bound, $1-\tfrac1m$, is trivial. At $\varepsilon=0$ the lemma is false (`run.py`): $a$ pays
and is priced $\tfrac12$, $b$ is priced $0$ and pays $1$; $b$ is never taken, every security is right on every take, and the fixed act $b$ earns $1$ against
her $\tfrac12$. The instances for (N2) and for a vanishing rate are in `FRONTIER.md` §1.

**Proposition V** † (the assembly was read by review 78 and by the third correctness review with Lemma 2 or the comparison accounts inside it; stated
conditionally here). Fix $\delta\in\Delta$. At every occasion $\mathrm{Reg}_k-\mathrm{Reg}^\delta_k=u(\delta(q_k),y_k)-U_k$, the opportunity being common to
the two regrets. So
$$\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}^\delta\rangle^{\mathcal R}_n=\bigl(\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}\rangle^{\mathcal R}_n\bigr)+\langle u(\delta(q),y)-U\rangle^{\mathcal R}_n ,$$
whose limit superior is at most $\bar\alpha/w$ by Theorem B (a) plus $\eta$ by (Her$_\eta$): (a). (b): under (Inv), $\mathrm{Reg}^\delta_k$ at a selected
episode is a function of $q_k$, fixed before the draws, and of the state, fixed before the coin; by balance in the form admitting the other outside inputs
(COMP Proposition F, *paper*) $\langle\mathrm{Reg}^\delta\rangle^{\mathcal R}_n-\langle\mathrm{Reg}^\delta\rangle^{\mathcal A}_n\to0$. $\Delta$ is finite or
the null sets are united over the finitely many $\delta:\mathcal V\to B$. $\square$

**The first route gives (Her$_\eta$) with $\eta=\varepsilon(1-\tfrac1m)$ for every $\delta$** †. For $v\in\mathcal V$ let $K_v$ be the R-starts with $q_k=v$.
By (Lab) the entry is in her record, and by (Pub) $q_k$ in her ledger, before her numbers are read: membership of $K_v$ is fixed before her draw. (Fix) makes
$U_k(b)=u(b,y_k)$, the state not depending on her act. On each infinite $K_v$, Lemma 2 (b) with $b=\delta(v)$ gives $\sum_{k<n,k\in
K_v}(u(\delta(v),y_k)-U_k)\le(\varepsilon(1-\tfrac1m)+o(1))|K_v\cap[0,n)|$; a finite $K_v$ contributes a bounded sum. Sum over the finite mesh and divide by
$|\mathcal R\cap[0,n)|\to\infty$ ((Coin)). $\square$ *The second route* is REFVALUE Theorem R′ applied to the sample $\mathcal R$, which (Lab) makes a sample
of hers, and to the best response to the published price, which (Pub) puts in her class (REFVALUE §7, Corollary Q): it gives (Her$_\eta$) for that rule with
$\eta=\tfrac{H_u}{4G}$. Neither route is part of the core: each rests on a hypothesis about her that is not derived.

**What her market corrects by itself** †. Lemma 2 (b) on $K$, which has no hypothesis on his market or his rule. For $K$ = "he took $x$, and that is in her
record before her numbers are read", membership is fixed before her draw. *It needs* the class to have the tests ((N1), (N2′) on $K$), her draw ((X), (Fix))
and a constant rate in $(0,1)$ on $K$, and *it carries the allowance* $\varepsilon(1-\tfrac1m)$; the earlier wording gave it for every class her list holds,
without the rate. *The persuasion instance* (`run.py`): prior $\tfrac13$; the word "good" always if good, half the time if bad. The best fixed act on "good"
in the approval decision is worth $0$ either way (posterior $\tfrac12$) and on "bad" is to reject: her regret is $\tfrac13$ per occasion, the best any fixed
response to the word achieves, against $0$ under disclosure.

**The pooled instance** [78]†, [3]† (`run.py`; the instance is review 78's replacement, kept; its numbers for an exploring principal are the third review's
repair). Labels delayed; window $0$; $\sigma\equiv1$; $G=16$. A fair bit $T$ is seen by him and absent from the record. $P(y=1\mid q)=q$ for his price
$q\in\{\tfrac14,\tfrac34\}$, each with probability $\tfrac12$, independent of $T$. Her signal $s$ is $y$ if $T=0$ and an independent fair coin if $T=1$. If
$T=0$ he chooses the reference himself (the publication of $q$). If $T=1$ he chooses an action that shows $q$ in a form she can read only when $s=1$; the coin
gives an R-start or an A-start. Her price is $P(y=1\mid\text{all she sees})$: on a reference-form episode $\tfrac{15}{16},\tfrac38,\tfrac58,\tfrac1{16}$ at
$(q,s)=(\tfrac34,1),(\tfrac34,0),(\tfrac14,1),(\tfrac14,0)$; under his action $q$ if $s=1$ and $\tfrac12$ if not. In the bet priced $\tfrac35$ her securities
"price less $\tfrac35$" for taking and $0$ for passing are exact conditional expectations given all she sees, so (N1), (N2), (N2′) hold on every class she can
see. Acting on $q$ has regret $\tfrac18$ on every sample. Hers, with no exploring, is $R_0=\tfrac1{12}$ on the reference-form pool, $\tfrac14$ on the R-starts
and $\tfrac{13}{80}$ on the A-starts. Exploring at rate $\varepsilon$ she takes a uniform act with that probability, whose regret is
$\tfrac12(\tfrac35\cdot\tfrac12)+\tfrac12(\tfrac25\cdot\tfrac12)=\tfrac14$ on each sample: her regrets are $(1-\varepsilon)R_0+\tfrac\varepsilon4$, that is
$\tfrac1{12}+\tfrac\varepsilon6$ on the pool and $\tfrac14$ on the R-starts. On the pool Lemma 2's conclusion holds
($\tfrac1{12}+\tfrac\varepsilon6\le\tfrac18+\tfrac\varepsilon2$); on the R-starts her shortfall against acting on $q$ is $\tfrac18$, more than
$\varepsilon(1-\tfrac1m)=\tfrac\varepsilon2$ exactly when $\varepsilon<\tfrac14$. So for $\varepsilon<\tfrac14$ the hypotheses on the pooled class do not give
(Her$_\eta$): the class must be the R-starts, which she cannot see without the entry. With the entry she knows $T=1$ there and acts on $q$.

## 8. What is proved, and what is not

Proved here: Lemma 0; Theorems I1, I2 and "Hence"; Corollary I1′; Propositions II, II′, G1 to G4; Theorem B (a), (c); Propositions L, Am, D, Inv in both
forms; Lemma 2; Proposition V from (Her$_\eta$); the derivation of (Her$_\eta$) from Lemma 2; what her market corrects by itself; the instances. Read by an
outside review and standing as read: Lemma 0, the level sets, Theorem I1's main clause, Theorem I2 with two of its three domains, Propositions G1, G2, G3, D,
the sampling lemma (review 78); Proposition II′, Theorem B (a), the step of Proposition L under (Excl), the instance of §5 (the third correctness review).
Changed in substance since any review read them, or never read: every proof marked †. Not proved: (Coh) on any day; (NI); (N2) or (N2′) from any list of
traders; membership of the class-conditioned traders of Proposition Am; that the merged Theorem A covers acts beyond the page's reading of its hypotheses;
anything in plain averages at a vanishing rate; anything for a generated run beyond the merged notes.
