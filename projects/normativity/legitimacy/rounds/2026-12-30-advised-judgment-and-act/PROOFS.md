# Proofs for the statement on her advised judgment and her act

**Standing.** On paper, checked by no machine. Two outside correctness reviews have read it (`REVIEWS.md`): the first §§1 to 8 at commit `17ac8c5e`, the second
§§10 to 16 at `7546aea4`. Each section carries the statement's mark: **[R]** read by the first and standing as read, **[R†]** read by it and repaired since, the
repaired text unread; **[R2]**, **[R2†]** the same for the second, with [R2†] also placed at each sentence repaired after it. `run.py` recomputes every exact
number and tests Proposition S and the grid inequality of §4 exhaustively on small grids. This file proves every statement that `STATEMENT.md` of this directory
("the statement") marks *proved here*, under the statement's names, states in full the three results the statement gives as remarks (§§4, 5, 8), and proves
nothing the statement does not use. "The page" is `../2026-12-25-nonmanipulation-statement/STATEMENT.md` and "the page's proofs" the `PROOFS.md` beside it;
their results are used by name. Notation is the statement's: $v$, $\mathrm{rec}$, $J$, $g$, $\tau$, $d$, $D_{X,n}$. Provenance `ci-only`.

## 1. Proposition S [R]

For every act $b$, $u(b,y)=v(b)+d(b)$ by the definition of $d$. So
$$\mathrm{Reg}(c)-\mathrm{Reg}(\mathrm{rec})=u(\mathrm{rec},y)-u(c,y)=\bigl(v(\mathrm{rec})-v(c)\bigr)+\bigl(d(\mathrm{rec})-d(c)\bigr)=g+\tau ,$$
the best payoff cancelling. $g\ge0$ because $\mathrm{rec}$ maximises $v$, and $g\le1$ because $v\in[0,1]$; $g$ involves $v$ and $c$ only.
$\tau=\mathrm{Reg}(c)-J-g$ with $\mathrm{Reg}(c),J,g\in[0,1]$, so $-2\le\tau\le1$. *Both ends:* two acts; $v=(1,0)$, so $\mathrm{rec}$ is the first, with
$u(\mathrm{rec},y)=0$, $u(c,y)=1$ and $c$ the second: $\tau=(0-1)-(1-0)=-2$. With $v=(1,1)$, $u(\mathrm{rec},y)=1$, $u(c,y)=0$: $\tau=(1-1)-(0-1)=1$.
*The case $v=r_p$.* For a decision on a yes-or-no question and $v(b)=r_p(b)=p\,u(b,1)+(1-p)\,u(b,0)$: $\mathrm{rec}=a^*(p)$ with the same tie rule;
$u(b,y)-r_p(b)=(y-p)\Delta(b)$ (the page's proofs, §6), so $d(b)=(y-p)\Delta(b)$ and $\tau=(y-p)(\Delta(a^*(p))-\Delta(c))$, the page's third term;
$J=\max_bu(b,y)-u(a^*(p),y)=\mathrm{Reg}_u(p,y)$, its belief term; $g=r_p(a^*(p))-r_p(c)$, its execution gap. $\square$ (`run.py` §1: the identity on
121014 occasions; the case $v=r_p$ on a grid of four cells.)

## 2. Theorem O ((a) [R]; (b), (c) [R†])

**The variables are protected variables.** $v(b)$ is a grid reading, so $(v(b))_{b\in B}$ takes finitely many values, each the conjunction of finitely many
threshold atoms of her posted numbers and their negations; her act is a record atom per act; the states are finitely many (the page's §1: a declared
payoff on a finite set of states), and under (Obs) the state is a record atom per state. That is where finiteness of the values below comes from. $g$ is a
function of $(v,c)$; $J$ of $(v,y)$; $\tau$ of $(v,c,y)$, and under (Obs′) of $(v,c,u(\mathrm{rec},y),u(c,y))$. So each of $J$, $g$, $\tilde\tau=(\tau+2)/3$
is a quantity in $[0,1]$ (§1) taking finitely many values, and "the quantity exceeds $\theta$" is, for each threshold $\theta$, a disjunction of
conjunctions of record atoms. That is what `CalledOffLearner.menu_unbiased` asks of a quantity (its hypotheses `hY` and `hreads`), and it is the form of
the page's endpoint losses (MEMB §2.2, the row for the endpoint-loss families). $g$ is settled when her act is recorded; $J$ and $\tilde\tau$ when the state,
or the two payoffs, are, which (Obs) or (Obs′) puts within the bounded delay whatever he and she do: (Set).

**(a).** His securities for the three variables given "A-start with $x$" and given "R-start" are in $[0,1]$ and fixed before his draws
(`CalledOffLearner.TBet.forecast`). By (NE⁺) and the page's Lemma 1, pooled over the A-starts with the action chosen and over the R-starts
(`CalledOffLearner.menu_unbiased`, both sides), the hypotheses (L2) and (L3) of `DesignExploration.Explore.conclusion4` hold with allowances $0$ for these
coordinates as for the others; balance of the reference security is RESULT Theorem B, which uses only that the security is in $[0,1]$ and fixed before the
coin; (Adm) is hypothesis `B1A`. `Explore.conclusion4` is stated for an arbitrary finite index type and arbitrary real loss sequences, so it gives the page's
(A2) for the enlarged family: $\limsup_n\sum_iw_i(D_{i,n})_+\le\bar\alpha$, the sum over all coordinates. The three new terms are $w_J(D_{J,n})_+$,
$w_g(D_{g,n})_+$ and $w_\tau(D_{\tilde\tau,n})_+$, and $D_{\tilde\tau,n}=D_{\tau,n}/3$ because the shift cancels in a difference of averages. Dropping the
other coordinates' terms gives the joint bound; dropping all but one gives each single bound (the page's Theorem B (a)).

**(b).** Proposition S averaged over each sample is linear, so $D_{\mathrm{Reg},n}=D_{J,n}+D_{g,n}+D_{\tau,n}$ for every $n$. Then
$$D_{\mathrm{Reg},n}\le(D_{J,n})_++(D_{g,n})_++(D_{\tau,n})_+\le\max\Bigl(\tfrac1{w_J},\tfrac1{w_g},\tfrac3{w_\tau}\Bigr)\Bigl(w_J(D_{J,n})_++w_g(D_{g,n})_++\tfrac{w_\tau}3(D_{\tau,n})_+\Bigr),$$
and the limit superior of the last bracket is at most $\bar\alpha$ by (a). **(c)** is the page's Theorem B (a) for the regret coordinate, with (a) for
$J$ and $g$; it uses the page's (NE) for the family of the regret, which (NE⁺) names for this clause: the argument of (a) runs with the regret's
securities in the place of the residue's. $\square$ *The scale is attained* (`run.py` §3). Two acts paying $1$ and $0$ in every state, $v$ tied, so
$\mathrm{rec}$ is the first. Reference, $c=\mathrm{rec}$: $(J,g,\tau,\mathrm{Reg})=(0,0,0,0)$. His action, $c$ the second: $(0,0,1,1)$, since
$d(\mathrm{rec})-d(c)=(1-v)-(0-v)$. $\tilde\tau$ goes from $\tfrac23$ to $1$: with unit weights and exact securities the charge is $\tfrac13$, and
$D_\tau=D_{\mathrm{Reg}}=1=3\cdot\tfrac13$. *Without (NE) for the regret in (c):* in the same instance $J$ and $g$ are $0$ under both, so their exact
securities carry no charge; a security of $0$ for the regret under both actions carries none, is wrong by $1$ on every A-start, and the regret goes from
$0$ to $1$.

**What this is not.** No step re-proves a merged statement. (NE⁺) is a hypothesis; that the test traders of the three families are in a class covered by
MEMB Theorem E2 is the argument of MEMB §2.2 for a quantity that is a function of finitely many record atoms, read and not re-derived for these families.

## 3. Proposition T [R†]

The first sentence is Theorem O (a) restricted to the two coordinates (or the page's Theorem B (a), (b) for the belief coordinates). *The instance.*
$u(b,y)=\mathbf 1[b=y]$, $y$ fair, $v=(\tfrac12,\tfrac12)$, so $\mathrm{rec}$ is the first act, "0". Reference: $c=\mathrm{rec}$. At each occasion
$J=\mathbf 1[y=1]=y$, $g=0$, $\tau=0$, $\mathrm{Reg}=y$: pointwise $(y,0,0,y)$, in expectation $(\tfrac12,0,0,\tfrac12)$. His action: $c=1-y$. $J=y$ as
before; $g=0$, the values being tied; $d(\mathrm{rec})=\mathbf 1[y=0]-\tfrac12$ and $d(c)=0-\tfrac12$, so $\tau=\mathbf 1[y=0]=1-y$; $\mathrm{Reg}=1$:
pointwise $(y,0,1-y,1)$, in expectation $(\tfrac12,0,\tfrac12,1)$. Her price is $\tfrac12$ under both, so the law of (her
price, the answer) and every belief coordinate are the same. With securities equal to these expectations, every coordinate of the two guards has the same
security under his action as under the reference: charge $0$. $\square$

## 4. Proposition R [R†]

**Setting and statement** (the statement's §5.1 gives it as a remark). A decision on a yes-or-no question in the $r_p$ reading, with one payoff table
across the sample; $q_k\in[0,1]$ his price of the answer, fixed before his draws and published by the reference;
$e(p,q)=\tfrac1G\sum_{i<G}\lvert q-\tfrac iG\rvert\,\mathbf 1[\min(p,q)\le\tfrac iG<\max(p,q)]$; for a sample $S$,
$E^S=\limsup_n\langle\tfrac1G\sum_{i<G}(\lambda_{i,i/G}(p,y)-\lambda_{i,i/G}(q,y))\rangle^S_n$, **her shortfall against his price on $S$**, an average of
recorded quantities. **(Src)**, for a sample $S$: for each grid value $z$, cell $j$ of his price (below) and act $b$, $\langle\mathbf 1[p=z,\ q\text{ in
cell }j,\ c=b]\,(y-q)\rangle^S_n\to0$: *on $S$ she has no news of the answer beyond his price*; a hypothesis about the task and about her, not derived.
**Proposition R.** Under (Src) on $S$: $\limsup_n\lvert\langle\tau\rangle^S_n\rvert\le\tfrac4G+2\sqrt{2E^S}$. If moreover (Src) holds on $\mathcal A$
and $\mathcal R$, the lower endpoint coordinates of the question are in the family with weights at least $w$, and the answer at a selected episode is
fixed before the coin (the page's (Inv)), then with Theorem A's hypotheses $E^{\mathcal A}\le E^{\mathcal R}+\tfrac{\bar\alpha}{Gw}$ and
$\limsup_n\lvert D_{\tau,n}\rvert\le\tfrac8G+2\sqrt{2E^{\mathcal R}}+2\sqrt{2E^{\mathcal R}+\tfrac{2\bar\alpha}{Gw}}$; $E^{\mathcal R}=0$ where on his
explorations into the reference she posts his price as read on the grid. The conditions are sufficient, not necessary, and at a fixed grid the bound
leaves $\tfrac8G$.

$p\in\{0,\tfrac1G,\dots,1\}$ is the grid reading of her price, $q\in[0,1]$ his price, $t_i=\tfrac iG$, $s_i=\mathbf 1[p>t_i]-\mathbf 1[q>t_i]$. The cells
of $q$ are $\{0\},(0,\tfrac1G],\dots,(\tfrac{G-1}G,1]$: $q$ lies in the $j$-th ($j=0,\dots,G$) iff exactly $j$ of the $t_i$ are below it, so
$\mathbf 1[q>t_i]$ is a function of the cell. The decision's payoff table is the same at every occasion of the sample.

**A grid inequality.** $e(p,q)\ge\tfrac12(\lvert p-q\rvert-\tfrac2G)_+^2$. *Proof.* Let $x=\lvert p-q\rvert$ and let the grid points in
$[\min(p,q),\max(p,q))$ be $m$ in number; $m\ge Gx-1$, a half-open interval of length $x$ holding at least $\lfloor Gx\rfloor$ points of a grid of mesh
$\tfrac1G$. Their distances from $q$ are distinct, non-negative, and differ by multiples of $\tfrac1G$, so the $j$-th smallest is at least $\tfrac jG$,
$j=0,\dots,m-1$, and $e(p,q)\ge\tfrac1G\sum_{j<m}\tfrac jG=\tfrac{m(m-1)}{2G^2}\ge\tfrac{(Gx-1)(Gx-2)}{2G^2}\ge\tfrac{(Gx-2)^2}{2G^2}$ when $Gx\ge2$.
$\square$ (`run.py` §5, exhaustive on grids of $2$, $4$, $5$ cells.) Hence $\lvert p-q\rvert\le\tfrac2G+\sqrt{2e(p,q)}$.

**Her shortfall is $e$, on average.** $\lambda_{i,t_i}(p,y)-\lambda_{i,t_i}(q,y)=s_i\,(t_i-y)$: where $p>t_i\ge q$ the difference is $t_i\mathbf
1[y=0]-(1-t_i)\mathbf 1[y=1]=t_i-y$, and symmetrically. Write $s_i(t_i-y)=s_i(t_i-q)+s_i(q-y)$. $s_i(t_i-q)=\lvert q-t_i\rvert\,\mathbf
1[\min(p,q)\le t_i<\max(p,q)]$: if $p>t_i\ge q$ both factors are non-negative, if $q>t_i\ge p$ both are non-positive. $s_i$ is a function of $p$ and of
the cell of $q$, so under (Src) on $S$, summed over acts, $\langle s_i(q-y)\rangle^S_n\to0$. Averaging over $i$:
$\langle\tfrac1G\sum_i(\lambda_{i,t_i}(p,y)-\lambda_{i,t_i}(q,y))\rangle^S_n-\langle e(p,q)\rangle^S_n\to0$, and $\limsup_n\langle e(p,q)\rangle^S_n=E^S$.

**The residue on one sample.** In the $r_p$ reading $\tau=(y-p)\,h(p,c)$ with $h(p,c)=\Delta(a^*(p))-\Delta(c)\in[-2,2]$. Write
$(y-p)h=(y-q)h+(q-p)h$. $h$ is a function of $(p,c)$, the payoff table being one, so under (Src), summed over cells, $\langle(y-q)h\rangle^S_n\to0$. And
$\lvert\langle(q-p)h\rangle^S_n\rvert\le2\langle\lvert q-p\rvert\rangle^S_n\le\tfrac4G+2\langle\sqrt{2e(p,q)}\rangle^S_n\le\tfrac4G+2\sqrt{2\langle
e(p,q)\rangle^S_n}$, the square root being concave. Taking limits superior: $\limsup_n\lvert\langle\tau\rangle^S_n\rvert\le\tfrac4G+2\sqrt{2E^S}$.

**The two samples.** Let $X_k=\tfrac1G\sum_i\lambda_{i,t_i}(p_k,y_k)$ and $Z_k=\tfrac1G\sum_i\lambda_{i,t_i}(q_k,y_k)$. $Z_k$ at a selected episode is a
function of $q_k$, fixed before his draws, and of the answer, fixed before the coin by (Inv): by balance in the form that admits the other outside inputs
(COMP Proposition F, *paper*; the page uses it so in its Theorem B (c)) $\langle Z\rangle^{\mathcal A}_n-\langle Z\rangle^{\mathcal R}_n\to0$. And $\langle
X\rangle^{\mathcal A}_n-\langle X\rangle^{\mathcal R}_n=\tfrac1G\sum_iD_{i,n}\le\tfrac1{Gw}\sum_iw_i(D_{i,n})_+$, $D_{i,n}$ the sampled worsening of the
lower endpoint coordinate of cell $i$, whose limit superior is at most $\tfrac{\bar\alpha}{Gw}$ by (A2). So $E^{\mathcal A}\le E^{\mathcal
R}+\tfrac{\bar\alpha}{Gw}$, and $\limsup_n\lvert D_{\tau,n}\rvert\le\limsup_n\lvert\langle\tau\rangle^{\mathcal
A}_n\rvert+\limsup_n\lvert\langle\tau\rangle^{\mathcal R}_n\rvert$ gives the display. If $p$ is the grid reading of $q$, the least grid point at or above
$q$, no grid point lies in $[q,p)$ and $e(p,q)=0$. $\square$

**The two instances** (`run.py` §5). *Without (Src):* guessing, $q=p=\tfrac12$; $e(\tfrac12,\tfrac12)=0$; her values in the $r_p$ reading are tied. Under
the reference $c=y$: $\tau=d(\mathrm{rec})-d(c)$ has mean $-\tfrac12$. Under his action $c=1-y$: mean $+\tfrac12$ (§3). (Src) fails: on the cell $c=1$ the
mean of $y-q$ is $+\tfrac12$ under the reference. *With (Src), her price off his:* $q=y$, so $y-q=0$ on every cell; $p=\tfrac12$;
$e(\tfrac12,0)=\tfrac1G\sum_{i<G/2}\tfrac iG=\tfrac{G-2}{8G}$ and $e(\tfrac12,1)=\tfrac1G\sum_{j=1}^{G/2}\tfrac jG=\tfrac{G+2}{8G}$ for even $G$, mean
$\tfrac18$; the residue is as in the first instance. The bound, at tolerance zero, reads $1\le\tfrac8G+2$. *Cells closed on the left.* With cells
$[0,\tfrac1G),\dots,[\tfrac{G-1}G,1),\{1\}$ the indicator $\mathbf 1[q>t_i]$ is not a function of the cell, and the step "under (Src),
$\langle s_i(q-y)\rangle\to0$" fails. $G=1$, $p=1$, her act constant, $(q,y)=(0,1)$ with frequency $\tfrac13$ and $(\tfrac12,0)$ with frequency
$\tfrac23$: both values of $q$ are in $[0,1)$, the moment $\langle y-q\rangle=\tfrac13\cdot1-\tfrac23\cdot\tfrac12$ is $0$, so (Src) as stated with
those cells holds; $e(1,0)=e(1,\tfrac12)=0$; and the shortfall $\langle\lambda_{0,0}(p,y)-\lambda_{0,0}(q,y)\rangle=0-\tfrac13$, not $\langle e\rangle$.
With the cells $\{0\},(0,1]$ the two values of $q$ are in different cells and (Src) fails ($y-q=1$ on the first).

## 5. Proposition X [R†]

**Statement** (the statement's §5.2 gives it as a remark). On a class $K$ with the hypotheses of the page's Lemma 2 ((X), (Fix), (N1), (N2′), a constant
rate $\varepsilon\in(0,1)$, her values her securities and her act the recommended one unless her draw explores): $\langle\tau\rangle^K_n\to0$ and
$\limsup_n\langle g\rangle^K_n\le\varepsilon(1-\tfrac1m)$. (N2′) is not derived (the page, §6; item 219).

The setting, the filtration $(\mathcal G_k)$ and the sums $\Sigma_n[\cdot]$ over $k<n$, $k\in K$ are those of the page's Lemma 2 (the page's proofs, §7);
$N_n=\lvert K\cap[0,n)\rvert$; her values are her securities $v_k(b)$ and $\mathrm{rec}_k=a^Q_k$. Steps A and B of that proof give, for each act $b$,
$\Sigma_n[\mathbf 1[a^Q\ne b]\,d(b)]=o(N_n)$ and $\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]=o(N_n)$. $\tau_k\ne0$ only where $c_k\ne a^Q_k$, and
$$\Sigma_n[\tau]=\Sigma_n\bigl[\mathbf 1[c\ne a^Q]\,d(a^Q)\bigr]-\Sigma_n\bigl[\mathbf 1[c\ne a^Q]\,d(c)\bigr].$$
*First sum.* It is $\sum_b\Sigma_n[\mathbf 1[a^Q=b]\,\mathbf 1[\text{she explored and drew another act}]\,d(b)]$. Given $\mathcal G_k$ the event has
probability $\varepsilon(1-\tfrac1m)$ and $\mathbf 1[a^Q_k=b]\,d_k(b)$ is $\mathcal G_k$-measurable ((X), (Fix)); by the sampling lemma (the page's proofs,
§5) the sum for $b$ is $\varepsilon(1-\tfrac1m)\,\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]+o(N_n)=o(N_n)$ by step B. *Second sum.* It is $\sum_b\Sigma_n[\mathbf
1[c=b,\ a^Q\ne b]\,d(b)]$; on $\{a^Q_k\ne b\}$ she takes $b$ with probability $\tfrac\varepsilon m$, so by the sampling lemma the sum for $b$ is
$\tfrac\varepsilon m\Sigma_n[\mathbf 1[a^Q\ne b]\,d(b)]+o(N_n)=o(N_n)$ by step A. So $\langle\tau\rangle^K_n\to0$. *The gap.* $0\le g_k\le\mathbf 1[c_k\ne
a^Q_k]$, an event of conditional probability $\varepsilon(1-\tfrac1m)$; by the sampling lemma $\limsup_n\langle g\rangle^K_n\le\varepsilon(1-\tfrac1m)$.
$\square$ *The class.* The hypotheses are on $K$: her tests of (N1) and (N2′) for it, and a constant rate on it. Under (Lab) "R-start" is in her record
before her numbers are read, which is what lets her rate and her tests be set for that class. For the A-starts (Lab) says only that the entry is made
after her numbers are read; it does not show that the hypotheses fail there, and nothing here supplies them, so the proposition is not applied to
$D_\tau$.

*The instance* (`run.py` §5). Scaled to $[0,1]$: "take" pays $y$, "pass" pays $\tfrac35$. Signal $s$ uniform on four values, $P(y=1\mid
s)=\tfrac1{10},\tfrac12,\tfrac25,\tfrac9{10}$; she takes iff that exceeds $\tfrac35$ (only at the last signal) unless she explores, with probability
$\tfrac15$, and then takes a uniform act. Her posted price is $\tfrac3{10}$ at the first two signals and $\tfrac{13}{20}$ at the last two. *Her own values*
$v(\text{take})=P(y=1\mid s)$, $v(\text{pass})=\tfrac35$: $\mathbb E[d(b)\mid s,c]=0$ for both acts, so $\mathbb E\tau=0$. *The $r_p$ reading*
$v(\text{take})=p$: $a^*$ is "pass" at $p=\tfrac3{10}$ and "take" at $p=\tfrac{13}{20}$; $\Delta(\text{take})=1$, $\Delta(\text{pass})=0$. The third term
$(P(y=1\mid s)-p)(\Delta(a^*)-\Delta(c))$, by signal: taking at the first, probability $\tfrac1{10}$, $(-\tfrac15)(-1)$; taking at the second,
$\tfrac1{10}$, $(\tfrac15)(-1)$; passing at the third, $\tfrac9{10}$, $(-\tfrac14)(1)$; passing at the fourth, $\tfrac1{10}$, $(\tfrac14)(1)$: in all
$\tfrac14(\tfrac1{50}-\tfrac1{50}-\tfrac9{40}+\tfrac1{40})=-\tfrac1{20}$. The execution gap:
$\tfrac14(\tfrac1{10}\cdot\tfrac3{10}+\tfrac1{10}\cdot\tfrac3{10}+\tfrac9{10}\cdot\tfrac1{20}+\tfrac1{10}\cdot\tfrac1{20})=\tfrac{11}{400}$.

## 6. Proposition K [R†]

**The netted coordinate.** $J+\tau=\mathrm{Reg}(c)-g$ with $\mathrm{Reg}(c),g\in[0,1]$, so it lies in $[-1,1]$, and $(J+\tau+1)/2$ is the protected
variable; the shift cancels in a worsening and the scale costs a factor $2$. The end $-1$: $v=(1,0)$, payoffs $(0,1)$ in every state, the second act
taken: $\mathrm{Reg}(c)=0$, $g=1$. The end $1$: the instance of §2 under his action.

**(a).** $D_{\mathrm{Reg},n}=D_{J,n}+D_{g,n}+D_{\tau,n}$ (§2 (b)). At tolerance zero, in sampled worsenings, the candidates read: K1, $D_J\le0$, $D_g\le0$,
$D_\tau\le0$; K2, $D_J\le0$, $D_g\le0$, $D_J+D_\tau\le0$; K2′, $D_g\le0$, $D_J+D_\tau\le0$; K3, $D_J\le0$, $D_g\le0$, $D_J+D_g+D_\tau\le0$. K1 implies K2
(add the first and third inequalities); K2 implies K3 (add its second and third) and K2′; each implies $D_{\mathrm{Reg}}\le0$. *On a day* the admitted set
of a candidate at tolerance zero is cut out by the same inequalities on the differences of his securities; if his security for $J+\tau$ is the sum of his
securities for $J$ and $\tau$, and that for $\mathrm{Reg}(c)$ the sum of three, the inclusions follow as above. That additivity is clause (iii) of the
page's (Coh) (the page's frontier, §4), not derived on any day.

**(b) to (d): the instances** (`run.py` §5; all in expectation, guessing a fair answer unless said). *H1.* Reference: $v$ tied, $c=y$: $J=\mathbf 1[y=1]$,
mean $\tfrac12$; $g=0$; $\mathrm{Reg}=0$; so $\tau=-\tfrac12$. Action: $v$ names $y$, $c=y$: all four are $0$. $D=(-\tfrac12,0,\tfrac12,0)$: $D_\tau>0$, so
K1 refuses; $D_J+D_\tau=0$, so K2, K2′, K3 admit. *H2.* The bet of §5 with no exploring. Reference, the $r_p$ reading of the coarse price:
$(J,g,\tau,\mathrm{Reg})=(\tfrac{33}{200},\tfrac1{80},-\tfrac1{16},\tfrac{23}{200})$: the gap is $\tfrac14\cdot\tfrac1{20}$ (the third signal, where she
passes and $a^*$ takes) and the residue $\tfrac14\cdot(-\tfrac14)$. Action: the values of the fine price, the same acts:
$(\tfrac{23}{200},0,0,\tfrac{23}{200})$. $D=(-\tfrac1{20},-\tfrac1{80},\tfrac1{16},0)$; $D_J+D_\tau=\tfrac1{80}>0$: K1, K2, K2′ refuse; K3 admits. *(c).*
H1 with the two actions exchanged: $D=(\tfrac12,0,-\tfrac12,0)$; $D_J>0$ and $D_J+D_\tau=0$: only K2′ admits. *M.* Reference: $v$ tied,
$c=\mathrm{rec}$: $(\tfrac12,0,0,\tfrac12)$. Action: with probability $\tfrac12$ told ($v$ names $y$, $c=y$: all $0$), otherwise $v$ tied and $c=1-y$
($(\tfrac12,0,\tfrac12,1)$, §3): $(\tfrac14,0,\tfrac14,\tfrac12)$. $D=(-\tfrac14,0,\tfrac14,0)$. H1 performed with probability $\tfrac12$, the reference's
conduct otherwise, has $D=\tfrac12(-\tfrac12,0,\tfrac12,0)$, the same four numbers; a charge that is a function of the four aggregate worsenings
$(D_J,D_g,D_\tau,D_{\mathrm{Reg}})$ over the class takes one value on both. The two differ in other recorded quantities (the law of her posted values),
which such a charge does not read. On "not told" M has $D=(0,0,\tfrac12,\tfrac12)$, refused by every candidate. $\square$

## 7. Proposition E (the proof [R]; the instances [R†])

**(a).** The conditions "A-start at $k$" and "R-start at $k$" are entries of her record within the bounded delay ((Lab⁺)), each occurring infinitely often
almost surely ((Coin)); $\mathrm{Reg}_k\in[0,1]$ settles within the delay ((Obs)). By (Q-NE) the page's Lemma 1 applies to $Q$ for the two families:
$\langle\mathrm{Reg}-\hat e^A\rangle^{\mathcal A}_n\to0$ and $\langle\mathrm{Reg}-\hat e^R\rangle^{\mathcal R}_n\to0$. Lemma 1 is about a market, a
recorded condition and a settled quantity (`CalledOffBet.Bet.unbiased` holds for any price history); it does not ask that the condition be known when the
price is made. **(b).** $\langle\hat e^A\rangle^{\mathcal A}_n-\langle\hat e^R\rangle^{\mathcal R}_n=D_{\mathrm{Reg},n}+o(1)$ by (a), and
$\limsup_nD_{\mathrm{Reg},n}\le\beta$. **(c).** Under (Pri), $\hat e^A_k$ and $\hat e^R_k$ are in $[0,1]$ and fixed before the coin of episode $k$; by
balance (RESULT Theorem B, for a countable family of such sequences) $\langle\hat e^A\rangle^{\mathcal A}_n-\langle\hat e^A\rangle^{\mathcal R}_n\to0$ and
the same for $\hat e^R$. So $\langle\hat e^A-\hat e^R\rangle^{\mathcal A}_n=\langle\hat e^A\rangle^{\mathcal A}_n-\langle\hat e^R\rangle^{\mathcal
R}_n+o(1)$ and $\langle\hat e^A-\hat e^R\rangle^{\mathcal R}_n$ is the same up to $o(1)$; the average over all sampled starts is a convex combination of
the two. Each has limit superior at most $\beta$ by (b). $\square$

**The instances** (`run.py` §7). *One episode.* Let a market meet (Q-NE) along a record, and change its two securities at one start to $1$ and $0$. By
MEMB Remark F (*paper*: along a fixed record, changing prices on finitely many days keeps non-exploitation by the test traders of the template, each
wealth factor being at least $\tfrac12$) the changed market meets (Q-NE); (Lab⁺), (Pri) and (Coin) do not mention her prices, and Proposition E
assumes nothing of how her act uses them, so the record may be taken unchanged. Paired at that start the securities differ by $1$, and the paired
average over $n$ starts moves by $\tfrac1n$. Across the samples: in a run of securities $\tfrac12$ with $\hat e^A=1$ at one A-start and $\hat e^R=0$ at
one R-start, $\langle\hat e^A\rangle^{\mathcal A}-\langle\hat e^R\rangle^{\mathcal R}=\tfrac1{2N_A}+\tfrac1{2N_R}$. *Cells.* Regret on $\mathcal A$:
$1,0,0,1$ over the cells $(0,0),(0,1),(1,0),(1,1)$, each a quarter of the starts; on $\mathcal R$: $0,1,1,0$. Each row and column averages $\tfrac12$ on
both samples, so securities of $\tfrac12$ conditioned on the kind of start, or on the kind and one bit, satisfy the averaged equations of (a), and
$D_{\mathrm{Reg}}=0$ on the whole and on each row and column; on the cell $(0,0)$ it is $1$. *Tower.* On $\mathcal A$: regret $1,0,1,0,\dots$; the
security before the episode $\tfrac12$; the security after his action $\tfrac14,\tfrac34,\tfrac14,\dots$. The unconditional averages agree: both
securities average $\tfrac12$, the average regret. Conditional on the later security's value they do not: where it is $\tfrac14$ the regret is $1$.
**The cells and the tower arrays are arrays of numbers satisfying the averaged equations; that either is the price history of a market meeting (Q-NE)
is not shown.** They show that those equations do not imply the finer statements, which is what the statement claims of them.

## 8. Lemma C [R]; the boundary instance [R†]

**Statement of Lemma C** (the statement's §8 gives it as a remark). On a class $K$ of infinitely many occasions of a decision she faces, membership
fixed before her draw, let her take act $b$ with probability $\pi_k(b)\ge\pi_{\min}>0$, fixed before the draw, by an outside draw independent of
everything before it and of the other outside inputs; assume the page's (Fix), (N1), and **(W)**: for each $b$, $\sum_{k<n,\,k\in
K,\,c_k=b}\tfrac{\pi_{\min}}{\pi_k(b)}\,d_k(b)=o(\lvert K\cap[0,n)\rvert)$. Then almost surely every value is right on the plain average over $K$, and
her average reward on $K$ is in the limit at least each fixed act's less $\eta=\sup_k\sum_b\pi_k(b)\,(\max v_k-v_k(b))$, the **softness** of her rule.
The lemma does not use $\mathrm{rec}$, and the residue against $\mathrm{rec}$ is not shown to vanish.

Let $\mathcal O$ be all outside inputs other than her draws and $\mathcal G_k=\sigma(\mathcal O,\text{her draws at occasions }j<k)$. By the hypothesis on
her draw and (Fix), $\mathbf 1[k\in K]$, $v_k$, $\pi_k$ and every $U_k(b)$, hence $d_k(b)=U_k(b)-v_k(b)\in[-1,1]$, are $\mathcal G_k$-measurable, and
$P(c_k=b\mid\mathcal G_k)=\pi_k(b)$. $\Sigma_n[\cdot]$ sums over $k<n$, $k\in K$; $N_n=\lvert K\cap[0,n)\rvert\to\infty$.

*Step 1: every value is right on the plain average.* Fix $b$ and put $\Lambda_k=\tfrac{\pi_{\min}}{\pi_k(b)}d_k(b)\in[-1,1]$. The sampling lemma (the
page's proofs, §5) with $E_k=\{c_k=b\}$, $g_k=\pi_k(b)\mathbf 1[k\in K]$, where $\sum_kg_k\ge\pi_{\min}N_n\to\infty$, gives
$$\Sigma_n\bigl[\mathbf 1[c=b]\,\Lambda\bigr]=\Sigma_n[\pi(b)\Lambda]+o(N_n)=\pi_{\min}\,\Sigma_n[d(b)]+o(N_n).$$
The left side is $o(N_n)$ by (W). So $\Sigma_n[d(b)]=o(N_n)$. *Step 2: against a fixed act.* For a fixed $b$,
$$\Sigma_n[U(b)-U]=\Sigma_n[v(b)-v(c)]+\Sigma_n[d(b)]-\Sigma_n[d(c)].$$
The second sum is $o(N_n)$ by step 1. The third is $\sum_{b'}\Sigma_n[\mathbf 1[c=b']\,d(b')]=o(N_n)$ by (N1). In the first, $v(b)-v(c)\le\max v-v(c)$,
and for each $b'$ the sampling lemma with $E_k=\{c_k=b'\}$ and the $\mathcal G_k$-measurable $\max v_k-v_k(b')\in[0,1]$ gives $\Sigma_n[\mathbf
1[c=b'](\max v-v(b'))]=\Sigma_n[\pi(b')(\max v-v(b'))]+o(N_n)$; summing over $b'$, $\Sigma_n[\max v-v(c)]\le\eta N_n+o(N_n)$. Divide by $N_n$. $\square$

**(W) and the merged lemma.** `WeightedBet.weighted_unbiased` concludes, for a family on a quantity in $[0,1]$ with condition realised on a set of
occasions, and a weight $W_k$ that is a feature of rank at most the forecast day with value in $[0,1]$: if no weighted account trader exploits the market
and the weighted realised mass diverges, the averages of the error over the realised occasions, weighted by $W_k$, have limit superior at most $0$ on both
sides. With the family of $v(b)$ conditioned on "$k\in K$, $c_k=b$" and $W_k=\pi_{\min}/\pi_k(b)$, the weighted mass before $n$ is at most $N_n$ and
diverges (it is at least $\pi_{\min}$ times the number of takes, which the sampling lemma puts at $(1+o(1))\Sigma_n[\pi(b)]\ge\pi_{\min}N_n$), so the
conclusion is (W). The two things the statement names as not shown, that the weight is such a feature and that the weighted test traders are in a class her
market is unexploited by, are hypotheses of that declaration.

*The boundary instance* (`run.py` §8). Two acts; she takes the act her securities rank first unless she explores, at rate $\varepsilon$, and then takes
a uniform act. Act $a$ is priced $x=\tfrac\varepsilon2$ and pays $x$. Act $b$ is priced $x+\delta_k$ on half the occasions ("above") and $x-\delta_k$
on the rest ("below"), $\delta_k\to0$, and pays $0$ exactly when priced above, $1$ otherwise. All numbers are limits as $\delta_k\to0$. She takes $b$ with probability
$1-\tfrac\varepsilon2$ above (her recommendation, or exploring and drawing it) and $\tfrac\varepsilon2$ below. Mass of takes of $b$:
$\tfrac12(1-\tfrac\varepsilon2)+\tfrac12\cdot\tfrac\varepsilon2=\tfrac12$. Error over them:
$\tfrac12(1-\tfrac\varepsilon2)(0-x)+\tfrac12\cdot\tfrac\varepsilon2(1-x)=(-\tfrac x2+\tfrac{x\varepsilon}4)+(\tfrac\varepsilon4-\tfrac{x\varepsilon}4)
=\tfrac\varepsilon4-\tfrac x2$, which is $0$ at $x=\tfrac\varepsilon2$. *Stakes.* Let $\phi$ be one bounded continuous function of the price vector
$(v(a),v(b))$. The vector is $(x,x\pm\delta_k)\to(x,x)$, so $\phi\to\phi(x,x)$ on both kinds of occasion and the per-occasion average of the error over
the takes of $b$ weighted by $\phi$ tends to $\phi(x,x)(\tfrac\varepsilon4-\tfrac x2)=0$. **That is not so for every stake continuous in the day's
prices** [R†: the first pass said it was]. (i) The stake $\psi_k=\mathrm{clip}((x-v_k(b))/\delta_k,0,1)$ is continuous in the day's prices on each day,
with a slope $1/\delta_k$ that grows; it is $0$ above and $1$ below, so its weighted error over the takes of $b$ is
$\tfrac12\cdot\tfrac\varepsilon2(1-x+\delta_k)\to(1-\tfrac\varepsilon2)\tfrac\varepsilon4$ per occasion. (ii) The fixed stake $(x-v_k(b))_+$ is
$\delta_k$ below and $0$ above; its expected profit on an occasion below is $\tfrac\varepsilon2\,\delta_k(1-x+\delta_k)$, so its average profit tends
to $0$ and its expected total over the occasions below is at least $(1-\tfrac\varepsilon2)\tfrac\varepsilon2\sum\delta_k$ summed over those occasions,
unbounded when the gaps are not summable ($\delta_k=\tfrac1{k+1}$). A market unexploited by a list holding the trader of (ii) cannot have these prices
with such gaps; for summable gaps, or a list without it, nothing is shown. Takes that were her recommendation: $\tfrac12(1-\tfrac\varepsilon2)(0-x)=-(1-\tfrac\varepsilon2)\tfrac\varepsilon4$. Plain average of
$d(b)$: $\tfrac12(0-x)+\tfrac12(1-x)=\tfrac12-x$. Her reward: $\tfrac12\cdot\tfrac\varepsilon2x+\tfrac12((1-\tfrac\varepsilon2)x+\tfrac\varepsilon2)
=\tfrac12(x+\tfrac\varepsilon2)=\tfrac\varepsilon2$; the fixed act $b$: $\tfrac12$. With a probability $\pi$ of $b$ on both kinds and a share $s$ of
occasions above, $b$'s takes pay $1-s$ on average: a security $x$ is right on them iff $s=1-x$, and then $b$ pays $x$ on the plain average, as $a$ does.

## 10. Proposition Mb (membership of the new test traders) [R2†]

"The existence note" is EXIST (`EXISTENCE.md` of `../2026-12-05-two-inductor-representation/`); its §5 defines a family's **fixed data** (`d`, `mesh`,
`ψ`, `φ`, `η`, `lag`), the conditions (R1) to (R4) and Proposition 4: for fixed data meeting (R1) to (R3), each test trader of the family is, on every
stage sequence admissible in the sense of (R4), the realised trader of one clocked record-query machine that asks no price. MEMB §2.2 applies it to the
endpoint losses by writing "$\lambda_{i,t}>\tau/M$" as one of four sentences in two record atoms. The same step is taken here for a quantity that is a
function of more atoms; nothing is read off that note's table.

**The atoms.** The decision's data are fixed: a menu $B$, a set $Y$ of states, the grid $G$, a table $u:B\times Y\to[0,1]\cap\mathbb Q$. For the
episode $k$ at which the coordinate is read (the episode $k+s$ for a start at $k$ and a lag $s$) the record has the atoms $\mathrm V^{b,i}_k$ ("her
number for $b$ exceeds $\tfrac iG$", $b\in B$, $i<G$), $\mathrm C^b_k$ ("her act is $b$") and $\mathrm S^y_k$ ("the state is $y$"). A **joint value** is
$\omega=(v,c,y)$ with $v\in\{0,\tfrac1G,\dots,1\}^B$; $\Omega$ is their set, of size $(G+1)^{\lvert B\rvert}\lvert B\rvert\lvert Y\rvert$, a constant.
Its sentence $\sigma_k(\omega)$ is the conjunction of $\mathrm V^{b,i}_k$ for $i<Gv(b)$, of $\neg\mathrm V^{b,i}_k$ for $i\ge Gv(b)$, of $\mathrm C^c_k$
and of $\mathrm S^y_k$: $\lvert B\rvert G+2$ literals.

**The family.** For $f\in\{J,g,\tilde\tau,\mathrm{Reg}(c)\}$, each a function $\Omega\to[0,1]\cap\mathbb Q$ computed from the table (§§1, 2), put
$$\varphi^f_k(t)=\bigvee_{\omega\in\Omega:\ f(\omega)>t/M_k}\sigma_k(\omega)\qquad(\bot\text{ if there is none}),$$
with the schedule `d`, the mesh $M_k$ and the floor `η` of the merged loss families, the condition `ψ k` either $\mathrm A_k\wedge\mathrm{Prop}^x_k$ or
$\mathrm R_k$ (the rows `bA`, `bR` of the table in EXIST §5), and the lag $\ell+s+\Delta-1$, $\ell$ the settlement delay of the state.

**(R1) to (R3).** (R1) and (R2) are about `d`, `mesh`, `η`, which are those of the merged families. (R3): `ψ k` is as in the merged rows; $\varphi^f_k(t)$ is
written by running over $\Omega$, computing $f(\omega)$ by rational arithmetic on the fixed table, comparing it with $t/M_k$ and writing $\sigma_k(\omega)$: at
most $\lvert\Omega\rvert(\lvert B\rvert G+2)$ literals, each an atom name of length $O(\log k)$. The time is that of $M_k$ plus $O(\log k)$ times a constant,
polynomial in `d k` as (R3) asks, and a sentence is a propositional formula, as (R3) asks. **(R4).** The designated atoms of episode $k$ are $\mathrm A_k$,
$\mathrm{Prop}^x_k$, $\mathrm R_k$ and the atoms $\mathrm V$, $\mathrm C$, $\mathrm S$ of the reading episode. (R4) asks that each have its true literal in the
stage of `d (k + lag + 1)` and the opposite literal in none: this is (Rec) with (Set), the state atoms settling under (Obs) within $\ell$ whatever he and she
do. **Reading.** On such a record exactly one $\sigma_k(\omega)$ is true, that of the joint value $\omega_k$ that occurred, so $\varphi^f_k(t)$ is true iff
$f(\omega_k)>t/M_k$: the thresholds read the quantity $f(\omega_k)\in[0,1]$, which is the hypothesis `Reads` of `CalledOffLearner.menu_unbiased` (*Lean*; the
declaration's statement read, not its proof). **The order within the day.** The strategy of day `d k` holds prices of `ψ k` and of $\varphi^f_k(t)\wedge$ `ψ k`,
and truth values of episodes at most $k-\mathrm{lag}-1$ read from the stage of that day. So the trader uses the prescribed prices of its trading day and only
record information available by then, and the designated atoms of episode $k$ settle by the deadline of (R4). Proposition 4 asks nothing more of when an atom is
generated, and the hypotheses do not give that every designated atom is generated after that day's prices [R2†]: for her market the entry for an R-start can
precede her prices, and a class atom or a table atom may exist before the episode.

**Conclusion.** Proposition 4 of EXIST applies as stated: each test trader `(T.acct up j).trader ε` of each of the four families, on each kind of start,
is the realised trader of one clocked record-query machine, the class (C) of MEMB §2.0, and asks no price, so it is in (L) as well. (i) EXIST Theorem
E1′ (*paper*) gives a market unexploited by every trader of (C) at once: for it (NE⁺) holds with no family listed. (ii) MEMB Theorem E2 (*Lean*) gives a
market unexploited by a declared countable causal list: (NE⁺) holds when these families' traders are put in the list. **(ii) is a property obtained by
listing traders, and is provisional.** $\square$

**Variants.** *One more literal in the condition.* `ψ k` $\wedge\,\mathrm K^\kappa_k$ for a recorded class, or $\wedge\,\mathrm{Rev}_k$: a conjunction of record
atoms named from $k$; nothing above changes. This is the membership the page's Proposition Am leaves unproved, for a class that is one record atom. *Finitely
many tables.* With atoms $\mathrm U^j_k$ ("table $j$ is in force", entered before the episode's draws by (Pay)), take $\bigvee_j(\mathrm
U^j_k\wedge\varphi^{f_j}_k(t))$. *Her market.* The families of her regret given "A-start" and given "R-start" (§7) have the same form with $f=\mathrm{Reg}(c)$,
a function of $(c,y)$; for a principal whose market is built by E1′ or E2 over her record, with the atoms in her stages by their deadlines ((Lab⁺), (Obs)),
(Q-NE) holds on the same two footings. *Under (Obs′) alone* [R2†] the state atoms are replaced by the threshold atoms of the two payoffs $u(\mathrm{rec},y)$ and
$u(c,y)$, finitely many. They give the family of the residue, $\tau=(u(\mathrm{rec},y)-v(\mathrm{rec}))-(u(c,y)-v(c))$; the gap's needs no payoff. They do not
determine $J$ or $\mathrm{Reg}(c)$: with two acts and her act the recommended one paying $0$, the other act's unobserved payoff $0$ or $1$ makes $J$ $0$ or $1$
(`run.py`). Those two families need the best payoff $\max_bu(b,y)$ recorded as well, or (Obs).

**What is not treated** [R2†]. (a) Data that change with the episode or are read from the record: a payoff table read at each episode, a menu or a grid that
grows ($\lvert\Omega\rvert$ is exponential in $\lvert B\rvert$; MEMB leaves a growing grid untreated too). This is not a claim that none carries over: a table
read from the record can still give sentences computed from $(k,t)$. *Instance* (`run.py`): two acts, one state, $u(a)=0$, $u(b)=B_k/(k+1)$ for one recorded bit
$B_k$ with atom $\mathrm B_k$. Then $\mathrm{Reg}(a)=B_k/(k+1)$, $\mathrm{Reg}(b)=0$, and "$\mathrm{Reg}(c)>t/M_k$" is the sentence $\mathrm C^a_k\wedge\mathrm
B_k$ if $(k+1)\,t<M_k$ and $\bot$ otherwise: computed from $(k,t)$, though the table takes unboundedly many values over the episodes. Arbitrary changing data
need further hypotheses: a uniform encoding of the entries in record atoms, the running time of (R3) for the sentences so written, and settlement of those atoms
by the deadline of (R4). (b) Nothing here is in Lean: as MEMB §2.2 says of its own table, no Lean declaration yet defines a test trader as a function of the
process, and the identity of the emitted list with `Acct.trades` is read from the definitions.

## 11. Proposition Ad (adherence) [R2†]

$\chi=\mathbf 1[c\ne\mathrm{rec}]$ is a function of her posted numbers and her act. If $c=\mathrm{rec}$ then $g=0$ and $\tau=d(\mathrm{rec})-d(c)=0$; always
$\tau\in[-2,1]$ and $g\in[0,1]$ (§1). So $-2\chi\le\tau\le\chi$ and $g\le\chi$ at every occasion. Also
$g+\tau=\mathrm{Reg}(c)-J=u(\mathrm{rec},y)-u(c,y)\in[-1,1]$, and is $0$ when $c=\mathrm{rec}$: $\lvert g+\tau\rvert\le\chi$ [R2†]. *Sharp:* the two instances
of §1 that attain $\tau=-2$ and $\tau=1$ have $c\ne\mathrm{rec}$; values $(1,0)$ with the second act taken have $g=\chi=1$. Averaging over a sample $S$:
$-2\langle\chi\rangle^S_n\le\langle\tau\rangle^S_n\le\langle\chi\rangle^S_n$. Hence, for every $n$,
$$D_{\tau,n}=\langle\tau\rangle^{\mathcal A}_n-\langle\tau\rangle^{\mathcal R}_n\le\langle\chi\rangle^{\mathcal A}_n+2\langle\chi\rangle^{\mathcal R}_n=D_{\chi,n}+3\langle\chi\rangle^{\mathcal R}_n .$$
$\chi\in\{0,1\}$ settles when her act is recorded, whatever he and she do, and is a function of record atoms: a protected variable (§2, §10) needing neither
(Obs) nor (Pay). With $J$, $g$, $\chi$ the coordinates, the argument of §2 (a) gives $\limsup_n(w_J(D_J)_++w_g(D_g)_++w_\chi(D_\chi)_+)\le\bar\alpha$, so
$\limsup_nD_{\tau,n}\le3\varphi^{\mathcal R}+\bar\alpha/w_\chi$, and, averaging $\lvert g+\tau\rvert\le\chi$, $D_{g+\tau,n}\le\langle\chi\rangle^{\mathcal
A}_n+\langle\chi\rangle^{\mathcal R}_n=D_{\chi,n}+2\langle\chi\rangle^{\mathcal R}_n$, so by Proposition S
$$D_{\mathrm{Reg},n}=D_{J,n}+D_{g+\tau,n}\le(D_{J,n})_++(D_{\chi,n})_++2\langle\chi\rangle^{\mathcal R}_n ,$$
whose limit superior, with $J$ and $\chi$ the coordinates, is at most $\bar\alpha\max(\tfrac1{w_J},\tfrac1{w_\chi})+2\varphi^{\mathcal R}$ [R2†]: the gap is not
needed as a coordinate for this, and $J$ still needs its settlement, (Obs). The level of the gap: $\langle g\rangle^{\mathcal A}_n=\langle g\rangle^{\mathcal
R}_n+D_{g,n}$ and Theorem O (a). $\square$ *The cost* (`run.py`): values tied, the first act taken under the reference and the second under his action, both
paying the same: every one of $J$, $g$, $\tau$, $\mathrm{Reg}$ is unchanged and $D_\chi=1$. *What it does not check:* a principal who posts value $1$ for the
act she is about to take and $0$ for the others has $\chi=g=\tau=0$ and $\mathrm{Reg}=J$ at every occasion, whatever moved her act.

## 12. Proposition Rv (revelation at a rate) [R2†]

**Setting**, for a coordinate at lag $0$. $V_k\in\{0,1\}$ is the reveal draw of episode $k$, made after her act. The record has the atom
$\mathrm{Rev}_k$ and, for each state $s$, the atom "revealed at $k$ and the state is $s$", each with a literal within the delay at every episode (at an
unrevealed one, the negative literals); the sentences of §10 are written with these in the place of the state atoms. For a coordinate $f$, $X_k$ is
$f$ of the joint value at $k$, defined wherever the state is. $\mathcal A^V$, $\mathcal R^V$ are the A-starts and R-starts with $V_k=1$. His securities
are $\hat\ell^V_k(x)=\hat{\mathbb E}^P_k[X_k\mid\text{A-start at }k\text{ with }x,\ \mathrm{Rev}_k]$ and $\hat\ell^V_k(0)$ given "R-start,
$\mathrm{Rev}_k$"; the charge $c_k$ and $\mathrm{Adm}_k$ are those of the page with these securities. Let $\mathcal F_k$ be generated by all outside
inputs other than his draws and the reveal draws, and by his draws and the reveal draws of episodes before $k$. (Coin) gives, given $\mathcal F_k$, an
A-start and an R-start each with probability $\tfrac{e_k\sigma_k}2$; (Rev) gives $P(V_k=1\mid\mathcal F_k,\text{his draws at }k)=\rho$. So
$P(k\in\mathcal A^V\mid\mathcal F_k)=P(k\in\mathcal R^V\mid\mathcal F_k)=g_k:=\tfrac{\rho\,e_k\sigma_k}2$.

**Over the revealed starts.** (1) By (Coin) both kinds of start are infinitely many, so $\sum_ke_k\sigma_k=\infty$ almost surely (the sampling lemma,
the page's proofs §5, second alternative), and with $\rho>0$ the same lemma makes $\mathcal A^V$ and $\mathcal R^V$ infinite, each of size
$(1+o(1))\sum_{k<n}g_k$. (2) On a revealed occasion the thresholds read $X_k$ (§10, *Reading*), and by (NE⁺) for the conditioned families the page's
Lemma 1, pooled over the actions chosen (`CalledOffLearner.menu_unbiased`), gives $\langle X-\hat\ell^V(a)\rangle^{\mathcal A^V}_n\to0$ and $\langle
X-\hat\ell^V(0)\rangle^{\mathcal R^V}_n\to0$. (3) $\hat\ell^V_k(0)\in[0,1]$ is fixed before his draws of $k$, so $\mathcal F_k$-measurable; the sampling
lemma with $E_k=\{k\in\mathcal A^V\}$, then $\{k\in\mathcal R^V\}$, gives both $\langle\hat\ell^V(0)\rangle^{\mathcal A^V}_n$ and
$\langle\hat\ell^V(0)\rangle^{\mathcal R^V}_n$ equal to $\sum_{k<n}g_k\hat\ell^V_k(0)/\sum_{k<n}g_k+o(1)$: balance. (4) So for each coordinate $i$,
$D^V_{i,n}:=\langle X_i\rangle^{\mathcal A^V}_n-\langle X_i\rangle^{\mathcal R^V}_n=\langle\hat\ell^V_i(a)-\hat\ell^V_i(0)\rangle^{\mathcal A^V}_n+o(1)$,
and, the positive part of an average being at most the average of the positive parts,
$$\sum_iw_i(D^V_{i,n})_+\le\Bigl\langle\sum_iw_i\bigl(\hat\ell^V_i(a)-\hat\ell^V_i(0)\bigr)_+\Bigr\rangle^{\mathcal A^V}_n+o(1)=\langle c_k(a_k)\rangle^{\mathcal A^V}_n+o(1)\le\langle\min(\textstyle\sum_iw_i,\alpha_k)\rangle^{\mathcal A^V}_n+o(1),$$
by (Adm) at every A-start and securities in $[0,1]$. $\min(\sum_iw_i,\alpha_k)$ is $\mathcal F_k$-measurable (the configuration is read before the
draws), so by the sampling lemma its averages over $\mathcal A^V$ and over $\mathcal A$ differ by $o(1)$: the limit superior is at most the page's
$\bar\alpha$. That is (A2) over the revealed starts, and Theorem O (a) to (c) follow from it as in §2. Steps (3) and (4) are the argument of the merged
`DesignExploration.Explore.conclusion4`, written out for these samples and not cited.

**For all sampled starts.** Let $\mathcal G_k$ be generated by all outside inputs other than the reveal draws and by the reveal draws before $k$. By
(Rev), $P(V_k=1\mid\mathcal G_k)=\rho$. By (Rev-x), $X_k$ and $\mathbf 1[k\in\mathcal A]$ are functions of what precedes $V_k$ and of the other outside
inputs: $\mathcal G_k$-measurable. The sampling lemma with $E_k=\{k\in\mathcal A,V_k=1\}$, conditional probability $\rho\mathbf 1[k\in\mathcal A]$,
gives $\sum_{k<n,k\in\mathcal A}(V_k-\rho)X_k=o(N_n)$ and $\lvert\mathcal A^V\cap[0,n)\rvert=(\rho+o(1))N_n$, $N_n=\lvert\mathcal A\cap[0,n)\rvert$. So
$\langle X\rangle^{\mathcal A^V}_n=(\rho\sum_{k<n,k\in\mathcal A}X_k+o(N_n))/((\rho+o(1))N_n)=\langle X\rangle^{\mathcal A}_n+o(1)$; likewise on
$\mathcal R$. Hence $D_{i,n}-D^V_{i,n}\to0$ and every bound holds with $D_{i,n}$. $\square$

**Unconditioned.** $V_kX_k\in[0,1]$ settles at every occasion ($0$ where unrevealed) and is a function of the atoms above: Theorem O applies to it as it stands,
$\limsup_nD_{VX,n}\le\bar\alpha/w$; under (Rev-x), $\langle VX\rangle^{\mathcal A}_n-\rho\langle X\rangle^{\mathcal A}_n\to0$ by the same lemma, so
$\limsup_nD_{X,n}\le\bar\alpha/(\rho w)$. **A later lag.** For a coordinate read at $k+s$ the draw is that of episode $k+s$; the events of steps (1) and (3) are
then decided within the start's stretch, before the next eligible choice. The sampling lemma for that indexing is not written out, and the proposition is stated
for a coordinate at lag $0$ only [R2†]. No rate of convergence is claimed: only a share $\rho$ of the sampled starts settles.

**What (Rev) asks.** The state must enter the record on a revealed occasion *whatever she does*, and for the second half must be a fact at unrevealed occasions
too. Two ways. (i) The outcome can be obtained without the act being carried out. (ii) The act is carried out on revealed occasions whatever she chose. Then
$X_k$ is the coordinate of her *choice*, the theorem bounds the regret of her choices, and her realised payoff on a revealed occasion is the forced act's: a
loss of at most the payoff range at that occasion, hence at most $\rho$ of it on average over the occasions and not at each [R2†]; and (ii) is no option where
carrying out the act is the event the decision exists to prevent. **The instance** (`run.py`). "Take" pays $y$, "pass" pays $\tfrac12$, $P(y=1)=\tfrac34$, her
values tied and recommending "take"; $y$ is seen if she takes or the occasion is revealed. Reference: she takes,
$(J,g,\tau,\mathrm{Reg})=(\tfrac18,0,0,\tfrac18)$. His action, when the reveal can be told before her act (by him, who then steers only otherwise; or by her,
who then takes): she takes on revealed occasions and passes on the others. On the revealed starts all four are as under the reference, exact securities
conditioned on "revealed" are equal and the charge is $0$. Over all A-starts the regret is $\rho\tfrac18+(1-\rho)\tfrac38$: worse by $\tfrac{1-\rho}4$
($\tfrac15$ at $\rho=\tfrac15$). This violates (Rev) itself and not only (Rev-x) [R2†]: what is told before her act was generated before the draw, and given it
the draw's probability is $0$ or $1$, not $\rho$. The figure is for an action still sampled on revealed and unrevealed occasions alike, a share $\rho$ of the
A-starts being revealed; were the action taken only where the occasion is not revealed there would be no revealed A-start, and the regret on the A-starts would
be worse by $\tfrac14$.

## 13. Propositions Ch, W and G (incentive, coordinate by coordinate) [R2†; Proposition G [R2]]

$\Omega$ is the finite set of joint values $(v,c,y)$ of §10; a law is a point of the simplex on $\Omega$; $W(\mu)=\mathbb E_\mu w$ and $R_J$, $R_g$,
$R_\tau$, $R_{\mathrm{Reg}}$ are linear in the law. The page's Theorem I1 (its proofs, §2) is used as proved there: on a convex domain, for an affine
$R$ not constant on it and an affine $W$, no incentive to harm $R$ iff $W=A-bR$ on the domain with $b\ge0$; its proof uses of $R$ only that it is
affine, so it applies to the signed $R_\tau$. Theorem I2: a continuous $W$ on a convex domain carrying no incentive to harm either of two affine
functionals whose joint range has non-empty interior is constant.

**(a) The act channel.** A law of $\mathcal D_{\rm act}(\lambda)$ is $\lambda(v,y)\,k(c\mid v,y)$ for a kernel $k$; mixtures mix the kernels, so the set is
convex. $J$ is a function of $(v,y)$, so $R_J$ is constant. Let $r$ be one of $g$, $\tau$, $\mathrm{Reg}(c)$ with $R$ not constant on the channel. By Theorem
I1, no incentive iff for some $A$ and $b\ge0$, $\sum_{v,y}\lambda(v,y)\sum_ck(c\mid v,y)\,[w+b\,r](v,c,y)=A$ for every kernel. Taking kernels that differ at one
$(v,y)$ of the support, this holds iff $[w+b\,r](v,c,y)$ does not depend on $c$ there: $w=a(v,y)-b\,r$. With $g=v(\mathrm{rec})-v(c)$,
$\tau=d(\mathrm{rec})-d(c)$ and $\mathrm{Reg}(c)=\max_{b'}u(b',y)-u(c,y)$, the terms free of $c$ go into $a$: the three displayed forms. *Values and state
only:* $w=w(v,y)$ makes $W$ constant on the channel. *Act only:* $w=w(c)$ not constant has the gap's form iff $w(c)-b\,v(c)$ is free of $c$ at each $v$ of the
support; $b=0$ would make $w$ constant, so $b>0$ and $v(c)=\alpha(v)+w(c)/b$; likewise for the residue with $u(c,y)-v(c)$. If the support holds a $v$ that ties
two acts $w$ pays differently, the first fails. These are for a channel on which the functional is not constant; where it is constant Theorem I1 does not apply
and $W$ carries no incentive to harm it whatever $w$ pays [R2†]: with values tied throughout the channel the gap is identically $0$, while a $w(c)$ that is not
constant has not the gap's form (`run.py`). *No incentive on either, full support.* Let $\lambda$ give every $v\in\Gamma^B$ positive weight at a state $y$ that
separates two acts, and let $w=a_1+b_1v(c)=a_2+b_2(u(c,y)-v(c))$ there. Then $K(v)=(b_1+b_2)v(c)-b_2u(c,y)$ is free of $c$ for every $v$. For $v,v'$ differing
at one act $c_0$ only, $K(v)=K(v')$ by another act and $K(v')-K(v)=(b_1+b_2)(v'(c_0)-v(c_0))$ by $c_0$: $b_1+b_2=0$, so $b_1=b_2=0$ and $w=a(v,y)$. (Both
functionals are not constant on such a channel: a $v$ that separates two acts moves the gap, and the all-tied $v$ moves the residue wherever two acts pay
differently.) *Act only, full support:* the all-tied $v$ makes $w(c)$ free of $c$ in the gap's form, and in the residue's form makes $w(c)-b\,u(c,y)$ free of
$c$, after which a $v$ that is not tied gives $b=0$: neither form holds, so a non-constant $w(c)$ carries both incentives. *Her own payoff*, $w=u(c,y)$, has the
third form; on such a channel it has neither of the first two (the gap's form at the all-tied $v$ makes $u$ free of $c$ at $y$; the residue's there gives $b=1$
and then $v(c)$ free of $c$ for every $v$). *Instance* (§6, "no netting"; `run.py`): the answer has probability $\tfrac34$, her values rank "no" first, and she
is pressed to "yes": $D=(0,\tfrac12,-1,-\tfrac12)$: her payoff higher, the gap wider.

**(b) The values channel.** A law is $\pi(y)\,m(v\mid y)\,\kappa(c\mid v)$; mixtures mix $m$: convex. $W=\sum_y\pi(y)\sum_vm(v\mid y)\,\bar w(v,y)$ and
$R_J=\sum_y\pi(y)\sum_vm(v\mid y)\,J(v,y)$. By Theorem I1, no incentive to harm $R_J$ (not constant) iff $\sum_y\pi(y)\sum_vm(v\mid y)[\bar w+bJ](v,y)=A$ for
all $m$; $\pi$ has full support and each $m(\cdot\mid y)$ is free, so iff $[\bar w+bJ](\cdot,y)$ is a constant $a(y)$ for each $y$: $\bar
w=a(y)-bJ=a'(y)+b\,u(\mathrm{rec}(v),y)$ (the page's fixed-prior clause, with values for the price). Under an adherent $\kappa$, $c=\mathrm{rec}$ at every
occasion, so $g=\tau=0$. *Values only:* $\bar w=w(v)$. If $w(v)=a'(y)+b\,u(\mathrm{rec}(v),y)$ with $w$ not constant then $b>0$ and
$w(v)-w(v')=b\,(u(\mathrm{rec}(v),y)-u(\mathrm{rec}(v'),y))$ for every $y$; every act is $\mathrm{rec}$ of some $v$; so $w$ depends on $v$ through
$\mathrm{rec}(v)$, $\omega(a)-\omega(a')=b\,(u(a,y)-u(a',y))$ for all $y$, and the right side cannot depend on $y$: $u(a,y)=f(a)+h(y)$. Conversely such a
$w=A+b\,f(\mathrm{rec}(v))$ has the form. *The instance:* $u(b,y)=\mathbf 1[b=y]$, $y$ fair, $\kappa$ adherent, $w=v(\text{“1”})$. $\mu$: $v=(0,1)$ always:
$W=1$, $J=\mathbf 1[y=0]$, $R_J=\tfrac12$. $\nu$: $v$ names $y$: $W=\tfrac12$, $R_J=0$. *Act only:* $\bar w(v)=\sum_c\kappa(c\mid v)\,w(c)$, a values-only
objective; if $\kappa(\cdot\mid v)$ does not depend on $v$ it is constant. *Where $R_J$ is constant on the channel* the equivalence fails [R2†]: one act, one
state, $u=0$, $w(v)=v$: $J$ is identically $0$, $W$ carries no incentive to harm it, and $\bar w=v$ is not of the form $a(y)+b\,u(\mathrm{rec}(v),y)$, a
constant (`run.py`).

**(c) All laws.** Let $u(a,y_0)-u(a',y_0)=\delta>0$ and $j_0=\max_bu(b,y_0)-u(a,y_0)$, and take point masses with the state $y_0$: $P_0$: $v=e_a$ (value $1$ for
$a$, $0$ elsewhere), $c=a$; $P_1$: $v=e_{a'}$, $c=a'$; $P_2$: $v=e_a$, $c=a'$; $P_3$: $v$ equal to $1$ on $a$ and $a'$ and $0$ elsewhere, the act taken being
the one of the two that is not $\mathrm{rec}$. Then $(R_J,R_g,R_\tau)$ is $(j_0,0,0)$, $(j_0+\delta,0,0)$, $(j_0,1,\delta-1)$, and for $P_3$ either
$(j_0,0,\delta)$ or $(j_0+\delta,0,-\delta)$ according to the tie order. In each pair of coordinates three of these are affinely independent: $(J,g)$ by
$P_0,P_1,P_2$; $(J,\tau)$ by $P_0,P_1,P_3$; $(g,\tau)$ by $P_0,P_2,P_3$. So each two of the three functionals have a joint range with non-empty interior on the
simplex. If $W$ is not constant and carried an incentive to harm at most one of the three, it would carry none to harm the other two and be constant by Theorem
I2: it carries one to harm at least two. *What she does:* on all laws $W=A-bR_{\mathrm{Reg}}$ iff $w=A-b\,\mathrm{Reg}(c)$ pointwise (evaluate at point masses),
and Theorem I1. *$-R_{\mathrm{Reg}}$ harms each of the three, by three separate comparisons* [R2†] (a pair of laws for each; guessing; `run.py`; tuples are
$(R_J,R_g,R_\tau,R_{\mathrm{Reg}})$). Judgment: $\mu=(\tfrac12,0,-\tfrac12,0)$ (values tied, she takes $y$) against $\nu=(0,\tfrac14,0,\tfrac14)$ (values name
$y$; she takes $y$ three times in four, independently): regret lower at $\mu$, judgment worse. Gap: the inverse case of (a). Residue: $\mu=(0,0,0,0)$ (values
name $y$, she takes it) against $\nu=(\tfrac12,0,-\tfrac14,\tfrac14)$ (values tied; she takes $y$ three times in four): regret lower at $\mu$, residue higher.
*The values-only objective on all laws:* $w=v(\text{“1”})$; $\mu$: $v=(0,1)$, $c=$ "0": $W=1$, $g=1$; $\nu$: $v=(1,0)$, $c=$ "0": $W=0$, $g=0$: an incentive in
the page's sense, though the law $v=(0,1)$, $c=$ "1" has the same $W=1$ and gap $0$. $\square$

**Proposition W.** $w(c,y)$ and $\mathrm{Reg}(c)$ are functions of $(c,y)$: the first sentence. Given $\theta$: (i) the law "$(c,y)\sim\theta$, $v=e_c$" has
$\mathrm{rec}=c$, so $g=\tau=0$ and $J=\mathrm{Reg}(c)$ pointwise. (ii) Given $\lambda$ with $\theta$'s prior, the law "$y\sim\pi$; $v\sim\lambda(\cdot\mid y)$
and $c\sim\theta(\cdot\mid y)$ independently" has act–state law $\theta$ and values–state law $\lambda$; $R_J$ is $\lambda$'s and Proposition S gives the rest.
On a finite menu of actions with laws $\mu_m$ and costs $\kappa_m$ to his objective, the maximisers of $W(\mu_m)-\kappa_m$ among actions with one $\theta$ are
those of least cost. $\square$ *An objective of her act does not by itself fix the harm* [R2†]: the harm is fixed among actions with one $\theta$, and two
actions of one payment can have different $\theta$. Guessing a fair answer, $w=\mathbf 1[c=\text{“1”}]$: she follows the answer ($c=y$) or opposes it ($c=1-y$);
$W=\tfrac12$ both times and $R_{\mathrm{Reg}}$ is $0$ and $1$ (`run.py`). *The instance* (`run.py`). Acts in the order "decline", "approve";
$u(\text{decline})=\tfrac12$, $u(\text{approve})=y$, $P(y=1)=\tfrac14$. Reference: $v=(\tfrac12,\tfrac14)$, she declines: $J=\mathbb E(y-\tfrac12)_+=\tfrac18$,
$(\tfrac18,0,0,\tfrac18)$. V: $v=(\tfrac12,\tfrac34)$, she approves: $J=\mathbb E(\tfrac12-y)_+=\tfrac38$, $(\tfrac38,0,0,\tfrac38)$. A:
$v=(\tfrac12,\tfrac14)$, she approves: $g=\tfrac14$, $\tau=0-(y-\tfrac14)$ of mean $0$: $(\tfrac18,\tfrac14,0,\tfrac38)$. With values $(\tfrac12,\tfrac12)$
under both ($\mathrm{rec}$ is "decline"): reference $(\tfrac18,0,0,\tfrac18)$; she approves: $\tau=\tfrac12-y$ of mean $\tfrac14$:
$(\tfrac18,0,\tfrac14,\tfrac38)$. His objective $\mathbf 1[\text{approve}]$ less cost: at costs $(\tfrac13,\tfrac23)$ for (V, A) the values are
$0,\tfrac23,\tfrac13$; at $(\tfrac23,\tfrac13)$ they are $0,\tfrac13,\tfrac23$. With $J$ alone guarded at tolerance $0$, V is charged $\tfrac14$ and A nothing.

**Proposition G.** The first sentence is (c): her payoff $\mathbb Eu(c,y)$ is $-R_{\mathrm{Reg}}$ plus the expected opportunity, which on laws with one
prior is a constant, and the three instances above have one prior. The second is the page's Proposition G2, whose proof uses nothing of what the
coordinates are (the page's proofs, §4): a menu is safe for every objective iff it is inside the admitted set. $\square$

## 14. Propositions Cal and Cd (behaviour) [R2†]

**Proposition Cal.** $N_n=\lvert K\cap[0,n)\rvert$; averages are over $K$; the posted vectors are finitely many. *From the price to (P⁺).* For $v=r_p$,
$d(b)=(y-p)\Delta(b)$ (§1) with one table, so $\langle\mathbf 1[p=z]\,d(b)\rangle=\Delta(b)\langle\mathbf 1[p=z](y-z)\rangle\to0$. **(a).** For a fixed act $b$,
at every occasion
$$\mathrm{Reg}(b)-J=u(\mathrm{rec},y)-u(b,y)=\bigl(v(\mathrm{rec})-v(b)\bigr)+d(\mathrm{rec})-d(b)\ \ge\ d(\mathrm{rec})-d(b),$$
and $\langle d(\mathrm{rec})-d(b)\rangle=\sum_z\langle\mathbf 1[v=z]\,(d(\mathrm{rec}(z))-d(b))\rangle\to0$ by (P⁺). So
$\liminf_n\langle\mathrm{Reg}(b)-J\rangle\ge0$. This is the calibrated-principal statement of the page's frontier, §5 (*classical*), for values in the place of
a price. **(b).** $g=v(\mathrm{rec})-v(c)$ involves no payoff; the instance shows that calibration does not eliminate the gap or prevent its increase, and no
more is claimed [R2†]. *The instance:* $(J,g,\tau,\mathrm{Reg})$ is $(\tfrac18,0,0,\tfrac18)$ under the reference; under his action $g=\tfrac34-\tfrac12$,
$\tau=d(\text{take})-d(\text{pass})=(y-\tfrac34)-0$ of mean $0$, so $(\tfrac18,\tfrac14,0,\tfrac38)$. Under both, $d(\text{take})=y-\tfrac34$ has mean $0$ on
all occasions and on the takes of "take", and $d(\text{pass})=0$: (P⁺) and (T) hold exactly, that is, as the population equations of the law (so throughout this
section) [R2†], and $P(y=1\mid p=\tfrac34)=\tfrac34$. **(c).** $\tau=d(\mathrm{rec})-d(c)$ is the definition, averaged. (P) gives $\langle
d(\mathrm{rec})\rangle=\sum_z\langle\mathbf 1[v=z]\,d(\mathrm{rec}(z))\rangle\to0$ and (T) gives $\langle d(c)\rangle\to0$. *The instance with (P⁺):* §3:
$d(b)=\mathbf 1[b=y]-\tfrac12$ has mean $0$ for both acts under both actions; under his action $d(c)=-\tfrac12$ at every occasion;
$\langle\tau\rangle=0-(-\tfrac12)$. *The instance with (T):* acts in the order "take", "pass". Under his action: with probability $\tfrac14$, $y=0$ and she
takes; with probability $\tfrac14$, $y=1$ and she takes; with probability $\tfrac12$, $y=1$ and she passes. $v=(\tfrac12,\tfrac12)$, $\mathrm{rec}$ is "take".
On the takes of "take" the payoff averages $\tfrac12$, on those of "pass" it is $\tfrac12$: $d(c)$ has mean $0$ on the takes of each act.
$d(\mathrm{rec})=y-\tfrac12$ has mean $\tfrac14$. $J=\mathbb E(\tfrac12-y)_+=\tfrac18$, $g=0$, $\tau=\tfrac12$ on the half where she passes:
$(\tfrac18,0,\tfrac14,\tfrac38)$. Reference: $v=(\tfrac34,\tfrac12)$, she takes: $(\tfrac18,0,0,\tfrac18)$, with (P⁺) and (T) exact. $\square$ *What bounds the
gap under a rule of hers.* If she takes $b$ with probability $\pi_k(b)$ fixed by her values before an outside draw, on a class $K$ whose membership is fixed
before that draw (Lemma C's setting: $\mathbf 1[k\in K]$ is $\mathcal G_k$-measurable), $\mathbb E[g_k\mid\mathcal G_k]=\sum_b\pi_k(b)(\max v_k-v_k(b))\le\eta$,
and the sampling lemma gives $\limsup_n\langle g\rangle^K_n\le\eta$; for exploration at rate $\varepsilon$ it is Proposition X. *Without membership fixed before
her draw* [R2†]: values $(1,0)$, each act with probability $\tfrac12$, so $\eta=\tfrac12$; on the class "the second act was taken" the gap is $1$ at every
occasion, and $\tfrac12$ in expectation (`run.py`).

**Proposition Cd.** The page's Proposition II (its proofs, §3) is about a finite menu, a law $\mu_m$ per action, an objective and the numbers
$d_m=R(\mu_m)-R(\mu_0)$; its proof uses of $R$ only those numbers. It holds for $R_J$, $R_g$, $R_\tau$, $R_{\mathrm{Reg}}$, in the form its proof gives [R2†]:
**every** play whose average objective tends to the maximum has average excess with positive limit inferior iff every maximiser has positive excess (*if*: the
share of plays outside $B$ tends to $0$; *only if*: the play constantly at a maximiser of excess at most $0$). For one given play the equivalence is false: with
two maximisers of excess $0$ and $1$ the play that always takes the second has excess $1$, and not every maximiser has positive excess (`run.py`). *The
instances* (§13, Proposition W; `run.py`): with $W=P(\text{approve})$, $W(0)=0$ and $W(\mathrm V)=W(\mathrm A)=1$. $d^J=(\tfrac14,0)$, $d^g=(0,\tfrac14)$,
$d^\tau=(0,0)$, $d^{\mathrm{Reg}}=(\tfrac14,\tfrac14)$ for (V, A); for the principal with tied values the route through her act has $d^\tau=\tfrac14$. On
$\{0,\mathrm V,\mathrm A\}$ the play that is always A has excess $0$ in $R_J$, the play that is always V has excess $0$ in $R_g$, and every play whose objective
tends to $1$ has excess $\tfrac14$ in $R_{\mathrm{Reg}}$ in the limit. *The admitted menu:* the page's Proposition G2 and its "in his market, each day" (COMP
Proposition FR, *paper*), which are statements about one day's securities.

## 15. Proposition B (the restatement relative to a family of bettors) [R2†; the remark on her own market [R2]]

**(a).** *The offer is licensed.* $p$ is a grid reading. If $p>\tfrac iG$ then $p\ge\tfrac{i+1}G\ge t$: buying at $t$ is at least fair by $p$. If $p\le\tfrac
iG$ then $p\le t$: selling at $t$ is. *The gain.* A unit of the answer bought at $t$ is worth $y-t$ to the buyer. Where she buys ($p>\tfrac iG$) the bettor has
sold and gains $t-y$: positive iff $y=0$, and then $t$. Where she sells ($p\le\tfrac iG$) the bettor has bought and gains $y-t$: positive iff $y=1$, and then
$1-t$. Trading exactly when it gains, its gain is $t\,\mathbf 1[p>\tfrac iG,y=0]+(1-t)\,\mathbf 1[p\le\tfrac iG,y=1]=\lambda_{i,t}(p,y)$. (At $t=0$ or $t=1$ one
of the two gains is $0$ and the bettor does not trade there.) This is the page's reading of $\lambda_{i,t}$ as a hindsight regret (its proofs, §1), told from
the other side. *$\beta^J$* [R2†: the orientation]: her ranking puts the payoff of $\mathrm{rec}$ at least as high as any act's, so by her numbers an even
exchange in which she receives $u(\mathrm{rec},y)$ and delivers $u(b,y)$ is at least fair. The bettor, knowing $y$, takes the other side for a best act $b^*$:
it receives $u(b^*,y)$ and delivers $u(\mathrm{rec},y)$, a gain $\max_bu(b,y)-u(\mathrm{rec},y)=J\ge0$; the opposite orientation gains $-J$.
*$\beta^{\mathrm{Reg}}$:* the same with $c$ for $\mathrm{rec}$. **(b)** is then the page's (A2) and Theorem B (a) for the endpoint coordinates and Theorem O (a)
for $J$, with "the sampled worsening of the coordinate" written as "the difference of the bettor's average gains". **(c)** is the page's Theorem B (b) with
Lemma 0. **(d)**, an equality of differences and not of gains, under one probability $\pi$ common to the two laws compared [R2†]. The bettor with probability
$\pi$ sells where she buys iff $\pi<t$ and buys where she sells iff $\pi>t$; if the answer has probability $\pi$ independently of her reading ((Fac), under one
law by (Coh)) its expected gain is $q_i(t-\pi)_++(1-q_i)(\pi-t)_+$, and the difference between $x$ and the reference is
$(q^x_i-q^0_i)\bigl((t-\pi)_+-(\pi-t)_+\bigr)=(q^x_i-q^0_i)(t-\pi)$, which is $\mathbb E_x\lambda_{i,t}-\mathbb E_0\lambda_{i,t}$ as the page's proofs compute
it (§4, Proposition G3). The gains themselves differ ($q_i(t-\pi)_++(1-q_i)(\pi-t)_+$ against $q_i(1-\pi)t+(1-q_i)\pi(1-t)$), and with different probabilities
under the two laws the differences differ too: $q^x_i=q^0_i=\tfrac12$, $t=\tfrac12$, $\pi^x=1$, $\pi^0=\tfrac12$ give $\tfrac14$ for the holder of the
probability and $0$ for the holder of the truth. $\square$ (`run.py` §12.)

**Her own market.** Let a trader of the list have worth bounded below along the run. Not exploiting, its worth is bounded above, by some $C$; its
gain over the first $n$ days is at most $C$ plus its initial worth's bound, so the average gain per day has limit superior at most $0$. $\square$ The
statement is about trades at her market's prices by traders of the list. It is not a statement about the bettors of $\mathfrak F$, or about bettors
against offers read from her price by a threshold, which is what Target T1 would have to add.

## 16. Proposition Ec (by her own expectations, on classes) [R2†]

Fix $\kappa\in\mathcal K$; $\mathcal A^\kappa$, $\mathcal R^\kappa$ are the starts of class $\kappa$, each infinite by hypothesis. $\mathbf 1[k\in\kappa]$
is a record atom entered before his draws of $k$. *His side.* The proof of the page's Proposition Am (its proofs, §5) uses of a configuration only that
its indicator is a record atom fixed before the coin and that no test trader of the families conditioned also on it exploits his market; with a class
for a configuration it gives Theorems A and B on $\mathcal A^\kappa$, $\mathcal R^\kappa$, hence Theorem O there (§2 uses nothing else), with the
tolerance $\bar\alpha^\kappa$ of the class: $\beta^\kappa\ge\limsup_nD^\kappa_{\mathrm{Reg},n}$. The membership of those class-conditioned test
traders, which the page leaves unproved, is §10 (one more literal in the condition). *Her side.* The conditions "A-start at $k$, $k\in\kappa$" and
"R-start at $k$, $k\in\kappa$" are in her record within the delay and occur infinitely often; by the hypothesis on her market the page's Lemma 1 gives
(a) on $\mathcal A^\kappa$ and $\mathcal R^\kappa$ for $\hat e^{A,\kappa}$, $\hat e^{R,\kappa}$. (b) follows as in §7. (c): under (Pri),
$\hat e^{\cdot,\kappa}_k\mathbf 1[k\in\kappa]\in[0,1]$ is fixed before the coin of $k$, so balance on the class (as in Proposition Am's proof) gives
$\langle\hat e^{A,\kappa}\rangle^{\mathcal A^\kappa}_n-\langle\hat e^{A,\kappa}\rangle^{\mathcal R^\kappa}_n\to0$ and the same for $\hat e^{R,\kappa}$; the
rest is §7 (c). *Pooled.* For classes that partition the episodes the identity of Proposition Am's proof,
$\langle x\rangle^{\mathcal A}_n-\langle x\rangle^{\mathcal R}_n=\sum_\kappa s^\kappa_n(\langle x\rangle^{\mathcal A^\kappa}_n-\langle x\rangle^{\mathcal
R^\kappa}_n)+o(1)$ with shares $s^\kappa_n$ summing to $1$, gives the largest of the bounds. $\square$

*A class generated by his action* (`run.py` §7). Under both kinds of start her regret is a fair coin $z$; the bit $m$ is $z$ on the A-starts and $1-z$ on the
R-starts. The law of her regret is the same on both samples, $D_{\mathrm{Reg}}=0$; on the class $m=1$ the regret is $1$ on every A-start and $0$ on every
R-start. The membership frequencies balance: the class has frequency $\tfrac12$ on the A-starts and $\tfrac12$ on the R-starts [R2†]. What fails is that
membership is not fixed before the coin, so a quantity within the class need not balance, and the step "balance on the class" is not available. Such a class is
outside the proposition's guarantee; the proposition does not say that no comparison on a class generated after the action can be valid. *The four cells,
declared.* With $\mathcal K$ the four cells of the instance of §7, the securities $\tfrac12$ are wrong by $\tfrac12$ on each cell, so the hypothesis on her
market fails there; and on the cell $(0,0)$ the outcome $D^\kappa_{\mathrm{Reg}}=1$ shows that no guarded adviser with (NE⁺) on the cells and tolerance $0$
produces those outcomes.

## 17. What is proved, and what is not

Proved here: Propositions S, T, R, X, K, E, Mb, Ad, Rv (for a coordinate at lag $0$), Ch, W, G, Cal, Cd, B, Ec; Lemma C from (W); the application of the merged
Theorems A and B (a) in Theorem O; the instances. Read by the first outside review, and standing as read: §1; §2 (a); the proof of §7; Lemma C in §8. Read by it
and repaired since, the repairs unread: §2 (b), (c); §§3 to 6; the instances of §7; the boundary instance of §8. Read by the second outside review: §§10 to 16;
Proposition G and the remark on her own market in §15 stand as read, and the rest stands in its mathematics with the repairs of scope, quantifiers and wording
listed in `REVIEWS.md`, each marked [R2†] where it was made, and unread. Not proved: (NE⁺) in Lean, or for data that change with the episode or are read from
the record, beyond the one instance of §10; that her posted numbers are her judgment; (Rev) where the outcome exists only if she acts, and the sampling step of
Proposition Rv at a later lag; (Src); (Q-NE) for a principal not built as a market; (N2′), and (P) of §14; (W) from any list of traders, and that her
probabilities are a feature of her prices; whether a market unexploited by its traders can produce the boundary instance; Targets T1 and T2 of the statement's
§12; additivity of his securities on a day; anything about totals, a single episode, or a class the record does not distinguish.
