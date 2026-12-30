# Proofs for the decomposition theorem on expected-value securities

**Standing.** On paper, checked by no machine and read by nobody outside; `run.py` recomputes every exact number. The statements are those of `STATEMENT.md`
("the page"), with its names and marks. This file proves what the page marks *proved here*. A statement the page marks *unchanged* is proved in
`PROOFS-LAWS.md` at the section the page's table of §3 names, for laws of (report, answer) and for the sampled comparison; §1 below says how its words are
read in the page's world and why each proof survives the reading. Provenance `ci-only`.

## 1. Notation, and the statements that carry over

Episodes, the record, the two markets $P$ and $Q$, securities, his draws (selection with probability $\sigma_k$, a fair coin), A-starts $\mathcal A$ and
R-starts $\mathcal R$, eligible choices $e_k$, coordinates, the charge $c_k$ and $\mathrm{Adm}_k$ are as on the page, §1. For a decision she faces: menu $B$,
$|B|=m$, act $c_k$, reward $U_k=U_k(c_k)\in[0,1]$, opportunity $O_k$, regret $\mathrm{Reg}_k=O_k-U_k$, action values $v_k(b)$, recommended act
$a^Q_k\in\arg\max_bv_k(b)$.

**The reading.** In `PROOFS-LAWS.md` put: *message* := action; *forecast* := his security; *report* := $\rho(p)$, the reading of her price on the grid;
*covered decision* := a decision taken from $\rho(p)$ by a best response. Then:

- §§1 to 5 and 10 there (Lemma 0, I1, I2, II, G1 to G4, F) are statements about laws on $\Gamma\times\{0,1\}$ and their proofs do not mention how the report
  arises; $\lambda_{i,t}(p,y)$ depends on $p$ through $\rho(p)$ only. They hold as written. G2's proof uses only that the admitted set is cut out by
  coordinatewise inequalities, so it holds for any family of coordinates. I1's first part uses only that $r_u$ is an affine functional on a convex domain.
- §6 there (Proposition L) is changed in one step, §5 below. §7 (Theorem V by the comparison accounts) holds for a principal who acts from a report rounded
  at random; the page adopts §6 below in its place and keeps §7's instances. §8 (Proposition Am) holds as written with "class" for "configuration" wherever
  the class is a record atom fixed before his draws. §9 (D, Inv, the second form) are pointwise identities in $(p,u,c,y)$ and hold with $p$ her belief price.
  §11 is at sequence level. §12 is extended by §2 below.
- Theorem A and Theorem B (b) are the merged statements. That they cover an action that is an act rests on the hypotheses of the declarations
  (`DesignExploration.Explore.conclusion4` is about indicator sequences, forecasts in $[0,1]$ and realised losses; `CalledOffLearner.Learner.T1` about recorded
  conditions and settled quantities): nothing in them says what an action is. What an act can break is (Rec), (Set) and the window, which are hypotheses.

## 2. Lemma 3: coherence on average

**(a)** Let $X_1,\dots,X_r$ be settled variables in $[0,1]$ with $\sum_jc_jX_{j,k}=c_0$ at every occasion $k$ of a recorded condition $C$, and suppose Lemma 1
holds for each $(X_j,C)$: $\langle X_j-\hat X_j\rangle^C_n\to0$, $\hat X_{j,k}$ the security. Then
$\langle\sum_jc_j\hat X_j-c_0\rangle^C_n=\sum_jc_j\langle\hat X_j-X_j\rangle^C_n\to0$. If the realised vectors $X_k=(X_{j,k})_j$ lie in a closed convex set
$\mathcal L$, so does their average, and $\operatorname{dist}(\langle\hat X\rangle^C_n,\mathcal L)\le\|\langle\hat X-X\rangle^C_n\|\to0$. $\square$ With
$X=(U,O,\mathrm{Reg})$ and the identity $U-O+\mathrm{Reg}=0$: his securities for payoff, opportunity and regret add up on average over the occasions an action
is taken. With $X$ the endpoint losses of a question this is `PROOFS-LAWS.md` §12's statement that (Coh)(i) holds on average.

**(c)** At $G=1$ the endpoint losses are $\mathbf 1[p\le0,y=1]$ and $\mathbf 1[p>0,y=0]$, indicators of disjoint events; every law gives them expectations
summing to at most $1$; securities $(1,1)$ belong to no law. Securities alternating $(1,1)$ and $(0,0)$ average to $(\tfrac12,\tfrac12)$, the vector of a law:
(a) can hold with no coherence on any day. Likewise securities $\hat U=1$, $\hat O=\tfrac12$, $\widehat{\mathrm{Reg}}=\tfrac12$ on even days and
$0,\tfrac12,\tfrac12$ on odd days violate $\hat U=\hat O-\widehat{\mathrm{Reg}}$ by $1$ every day and satisfy it on average (`run.py`).

**The target (item 218).** Along the eligible days $K_x$ on which an action $x$ is chosen, with $\sum_{k\in K_x}\sigma_k=\infty$: (i)
$\operatorname{dist}(\hat L_k(x),\mathcal L)\to0$ for the belief coordinates; (ii) his security before a recorded item of information less the price-weighted
average of his securities with it tends to $0$; (iii) $\hat U_k(x)-\hat O_k(x)+\widehat{\mathrm{Reg}}_k(x)\to0$ where he holds all three. The cited theorem
(the page's Lemma 3 (b)) is for unconditional expectations of provably related variables with coefficients generable from prices; the conditional securities
here are floored ratios of prices, to which it does not apply as stated. Not claimed.

## 3. Lemma 2

Let $\mathcal O$ be all outside inputs other than her exploration draws and $\mathcal G_k=\sigma(\mathcal O,\text{her draws at occasions }j<k)$. By (X) and
(Fix), $\mathbf 1[k\in K]$, $v_k(\cdot)$, $a^Q_k$, $\varepsilon_k$ and every $U_k(b)$ are $\mathcal G_k$-measurable; given $\mathcal G_k$ she explores
($X_k=1$) with probability $\varepsilon_k$ and then takes $D_k$ uniform on $B$; $c_k=D_k$ if $X_k=1$ and $a^Q_k$ otherwise. Put
$d_k(b)=U_k(b)-v_k(b)\in[-1,1]$. On $\{c_k=b\}$ the realised error $U_k-v_k(b)$ is $d_k(b)$.

**Sampling lemma** (the martingale argument of `PROOFS-LAWS.md` §6 (b)). Let $E_k$ be an event determined by her draw at $k$ with
$P(E_k\mid\mathcal G_k)=g_k$, and $\Lambda_k\in[-1,1]$ be $\mathcal G_k$-measurable. Almost surely on $\{\sum_kg_k=\infty\}$:
$\sum_{k<n}(\mathbf 1_{E_k}-g_k)\Lambda_k=o(\sum_{k<n}g_k)$ and $|\{k<n:E_k\}|/\sum_{k<n}g_k\to1$. On $\{\sum_kg_k<\infty\}$ only finitely many $E_k$ occur
(Borel–Cantelli in its conditional form) and both sums are bounded. *Proof.* $Z_k=(\mathbf 1_{E_k}-g_k)\Lambda_k$ is a martingale difference for
$(\mathcal G_{k+1})$ with conditional variance at most $g_k$; with $S_n=\sum_{k<n}g_k$, $\sum_kZ_k/(1+S_{k+1})$ is bounded in $L^2$, converges, and
Kronecker's lemma gives the claim. $\square$

**(a)** Fix $b$ and put $K'=K\cap\{a^Q\ne b\}$. On $K'$ the act $b$ is taken exactly when $X_k=1$ and $D_k=b$: $g_k=\tfrac{\varepsilon_k}m\mathbf 1[k\in K']$.
Where $\sum_{K'}\varepsilon_k=\infty$ the takes are infinitely many, (N2) gives $\sum_{k<n,\,k\in K',\,c_k=b}d_k(b)=o(\#\text{takes})=o(\sum_{k<n,k\in
K'}\varepsilon_k)$, and the sampling lemma with $\Lambda_k=d_k(b)\mathbf 1[k\in K']$ turns the left side into
$\tfrac1m\sum_{k<n,k\in K'}\varepsilon_kd_k(b)+o(\sum_{k<n,k\in K'}\varepsilon_k)$. $\square$

**(b)** Let $\varepsilon_k=\varepsilon$ on $K$, $N_n=|K\cap[0,n)|\to\infty$, and write $\Sigma_n[\cdot]$ for sums over $k<n$, $k\in K$.

*Step A: $\Sigma_n[\mathbf 1[a^Q\ne b]\,d(b)]=o(N_n)$.* If $K'$ is infinite this is (a) with a constant rate; if finite the sum is bounded.

*Step B: $\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]=o(N_n)$.* On $\{a^Q_k=b\}$ she takes $b$ with probability $\theta=1-\varepsilon+\tfrac\varepsilon m>0$. By the
sampling lemma, $\Sigma_n[\mathbf 1[c=b,a^Q=b]\,d(b)]=\theta\,\Sigma_n[\mathbf 1[a^Q=b]\,d(b)]+o(N_n)$. By (N1),
$\Sigma_n[\mathbf 1[c=b]\,d(b)]=o(N_n)$ (bounded if the takes are finitely many); by (N2), $\Sigma_n[\mathbf 1[c=b,a^Q\ne b]\,d(b)]=o(N_n)$. Subtract and
divide by $\theta$.

*Step C: the recommended act does as well as $b$.* From A and B, $\Sigma_n[d(b')]=o(N_n)$ for every $b'$: each security is right on the plain average over
$K$. Since $v_k(b)\le v_k(a^Q_k)$,
$$\Sigma_n\bigl[U(b)-U(a^Q)\bigr]=\Sigma_n\bigl[d(b)-d(a^Q)+v(b)-v(a^Q)\bigr]\le\Sigma_n[d(b)]-\sum_{b'}\Sigma_n\bigl[\mathbf 1[a^Q=b']\,d(b')\bigr]=o(N_n).$$

*Step D: the cost of exploring.* $U_k(a^Q_k)-U_k\le\mathbf 1[X_k=1,D_k\ne a^Q_k]$, an event of conditional probability $\varepsilon(1-\tfrac1m)$ on $K$; by
the sampling lemma $\Sigma_n[U(a^Q)-U]\le\varepsilon(1-\tfrac1m)N_n+o(N_n)$. Add C and D. $\square$ There are finitely many acts, so the exceptional null sets
unite.

**(N2) cannot be dropped** (`run.py`). Two acts, $\varepsilon=\tfrac15$, $\theta=\tfrac9{10}$. $a$: $U(a)=v(a)=\tfrac12$. Type-1 occasions (half): $v(b)=1$,
$U(b)=\tfrac89$, so $b$ is recommended; type-2: $v(b)=0$, $U(b)=1$, so $a$ is. Per occasion the takes of $b$ contribute
$\tfrac12\cdot\tfrac9{10}\cdot(-\tfrac19)+\tfrac12\cdot\tfrac1{10}\cdot1=0$ to the error of $v(b)$, and the takes of $a$ nothing: (N1) holds for both acts
on the class of all occasions. (N2) fails for $b$: its takes at type 2 err by $1$. Her expected reward is
$\tfrac12(\tfrac9{10}\cdot\tfrac89+\tfrac1{10}\cdot\tfrac12)+\tfrac12(\tfrac9{10}\cdot\tfrac12+\tfrac1{10}\cdot1)=\tfrac7{10}$; the fixed act $b$ earns
$\tfrac12(\tfrac89+1)=\tfrac{17}{18}$. The pooled error of a security vanishes while it is too high where the act is chosen and too low where it is not.

**A vanishing rate: the plain average can fail** (`run.py`). Block $n\ge1$ has $L_n=4\cdot81^n$ occasions; on its first quarter $\varepsilon=9^{-n}$ and
$U(b)=0$, on the rest $\varepsilon=9^{-n-1}$ and $U(b)=1$; the rate is non-increasing and $\sum\varepsilon=\infty$. $v(b)=\tfrac14$, $U(a)=v(a)=\tfrac12$
throughout, so $a$ is always recommended and every take of $b$ is an exploration. In each block the $\varepsilon$-weighted average of $U(b)$ is
$\tfrac{(3/4)(1/9)}{1/4+(3/4)(1/9)}=\tfrac14=v(b)$: (a), (N1) and (N2) hold in expectation for the class of all occasions (almost surely for independent
draws, by the sampling lemma). The plain average of $U(b)$ is $\tfrac34$; hers tends to $\tfrac12$. On the class "the last three quarters of a block" the
security $\tfrac14$ faces rewards $1$: a list holding the traders of that class excludes the market. Which families of classes give the plain form at a
vanishing rate is the target of item 219.

**(Fix).** If the world pays $b$ nothing when it is explored and $1$ when it is recommended, $v(b)=0$ is right on every take, $b$ is never recommended, and
"the reward of the fixed act $b$" has no value fixed before her draw: the comparison of the lemma is undefined. The public literature's failures of this
decision theory are of that kind (`RELATED.md` work 22).

## 4. Line I: her payoff less her opportunity

**Corollary I1′.** By I1, an expected-value objective carries no incentive to harm iff $W=A-bR$ on $\mathcal D$ with $b\ge0$, $R=\mathbb E\,\mathrm{Reg}$.
$\mathbb EU=\mathbb EO-R$ gives $A-bR=A+b(\mathbb EU-\mathbb EO)$. For $W=\mathbb EU$: $\mathbb EO-R=A-bR$ on $\mathcal D$ iff $\mathbb EO=A+(1-b)R$. If
$\mathbb EO$ is constant on $\mathcal D$, take $b=1$. If $\mathcal D$ holds $\mu,\nu$ with $\mathbb E_\mu O-\mathbb E_\nu O>R(\mu)-R(\nu)>0$, then
$W(\mu)>W(\nu)$ and $R(\mu)>R(\nu)$: an incentive. *Instance* (`run.py`). Under $\nu$: $O=0$, $\mathrm{Reg}=0$, $U=0$. Under $\mu$: $O=1$,
$\mathrm{Reg}=\tfrac12$, $U=\tfrac12$: her payoff is up by $\tfrac12$ and her regret up by $\tfrac12$. With weight $1$ on the regret coordinate the action is
charged $\tfrac12$ and is inadmissible at tolerance $0$, whatever it does to $O$: the charge takes positive parts coordinate by coordinate. $\square$ Of his securities the corollary is asserted under (Coh)(i) and
(iii), or with $\hat U$ defined as $\hat O-\widehat{\mathrm{Reg}}$.

## 5. Lines II and IV

**Proposition II′.** Fix a coordinate $i$. By (NE) and Lemma 1 in its pooled form over the sample of A-starts with the action chosen
(`CalledOffLearner.menu_unbiased`, two-sided): $\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n\to0$. By Lemma 1 for the condition "R-start":
$\langle\ell_i-\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$. $\hat\ell_{k,i}(0)\in[0,1]$ is fixed before the draws of $k$, so by the balance theorem (RESULT
Theorem B) $\langle\hat\ell_i(0)\rangle^{\mathcal A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$ almost surely. Then
$D_{i,n}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n=\langle\hat\ell_i(a)\rangle^{\mathcal A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal
R}_n+o(1)=\langle\hat\ell_i(a)-\hat\ell_i(0)\rangle^{\mathcal A}_n+o(1)$. $\square$ (A1) is the half "$\le$".

**Theorem B (a), (c).** (a) $w_j(D_{j,n})_+\le\sum_iw_i(D_{i,n})_+$ and (A2). (c) Pointwise $U=O-\mathrm{Reg}$, so
$$\langle U\rangle^{\mathcal A}_n-\langle U\rangle^{\mathcal R}_n=-\bigl(\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}\rangle^{\mathcal R}_n\bigr)-\bigl(\langle O\rangle^{\mathcal R}_n-\langle O\rangle^{\mathcal A}_n\bigr),$$
and the limit inferior is at least $-\bar\alpha/w_j-\varepsilon_O$. Under (Inv), $O_k$ at a selected episode is fixed before the coin, and balance gives
$\varepsilon_O=0$. Under (Opp) the coordinate $1-O$ has sampled worsening $\langle O\rangle^{\mathcal R}_n-\langle O\rangle^{\mathcal A}_n$, so
$\varepsilon_O\le\bar\alpha/w_O$ by (A2); and $w_j(D_j)_++w_O(D_O)_+\le\bar\alpha$ gives $(D_j)_++(D_O)_+\le\bar\alpha/\min(w_j,w_O)$. $\square$

**The instance (every regret zero, payoff down by $1$).** $u(\text{take},y)=y$, $u(\text{pass},y)=0$; $O=y$. Reference: $y=1$, her price $1$, she takes;
$U=O=1$, $\mathrm{Reg}=0$, every $\lambda_{i,t}(1,1)=0$. His act: $y=0$, her price $0$, she passes; $U=O=0$, $\mathrm{Reg}=0$, every $\lambda_{i,t}(0,0)=0$.
All regret and belief coordinates agree; $\varepsilon_O=1$; the coordinate $1-O$ goes from $0$ to $1$.

**Proposition L under (Excl).** In `PROOFS-LAWS.md` §6 (a), the sentence "By (Inv+) the answer is a function of $\mathcal F_k$-measurable quantities, the
same whatever the draws at $k$" is replaced by: by (Excl) each lag-$0$ protected variable is one function of $\mathcal F^-_k$ when $a_k$ is taken, which
is the case at an A-start and at an unselected episode alike, and another when the reference is taken. With (Lab) for her record, $\Lambda_k$ and
$\Lambda^R_k$ are defined at every eligible $k$ and are $\mathcal F^-_k$-measurable; (b) to (d) there use nothing else. (Excl) does not ask that the two
functions agree: an act may move the answer. The instance against the coin-only form stands: the answer equal to the indicator of selection violates (Excl).
$\square$ Her exploration draws are among the other outside inputs: (Coin) is conditional on them.

## 6. Line V, and comparative strengths

**Proof of Theorem V.** For $v\in\mathcal V$ let $K_v$ be the R-starts with $q_k=v$. By (Lab) the entry is in her record, and by (Pub) $q_k$ in her ledger,
before her prices are read: membership of $K_v$ is fixed before her draw. Fix $\delta$. On each infinite $K_v$, Lemma 2 (b) with $b=\delta(v)$ and rate
$\varepsilon$ gives $\sum_{k<n,k\in K_v}(U_k(\delta(v))-U_k)\le(\varepsilon(1-\tfrac1m)+o(1))|K_v\cap[0,n)|$; a finite $K_v$ contributes a bounded sum.
Summing over the finite mesh and dividing by $|\mathcal R\cap[0,n)|\to\infty$ ((Coin)):
$\limsup_n\langle U(\delta(q))-U\rangle^{\mathcal R}_n\le\varepsilon(1-\tfrac1m)$. The opportunity $O_k$ is common to the two regrets at each occasion, so
this is (2): $\limsup_n(\langle\mathrm{Reg}\rangle^{\mathcal R}_n-\langle\mathrm{Reg}^\delta\rangle^{\mathcal R}_n)\le\varepsilon(1-\tfrac1m)$. (1): by (A2),
$\limsup_n(\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}\rangle^{\mathcal R}_n)\le\bar\alpha/w$. Adding gives (a). (b): under (Inv),
$\mathrm{Reg}^\delta_k$ at a selected episode is a function of $q_k$, fixed before the draws, and of $O_k$ and $U_k(\delta(q_k))$, fixed before the coin; by
balance in the form admitting the other outside inputs (COMP Proposition F) $\langle\mathrm{Reg}^\delta\rangle^{\mathcal R}_n-\langle\mathrm{Reg}^\delta
\rangle^{\mathcal A}_n\to0$. (c): $U=O-\mathrm{Reg}$ and $U(\delta(q))=O-\mathrm{Reg}^\delta$ in (a), with
$\langle O\rangle^{\mathcal A}_n-\langle O\rangle^{\mathcal R}_n\ge-\varepsilon_O-o(1)$. There are finitely many $\delta$. $\square$

*What Lemma 2's hypotheses are here.* (Fix) at an R-start: her reward from each act is fixed before her draw. (N1), (N2) for the classes $K_v$: her traders
are conditioned on the entry and the published value. Her rate is constant on the R-starts, which she is told; elsewhere it is free, so her overall frequency
of exploring vanishes with $\sigma_k$ where it vanishes off the R-starts. With a rate that vanishes on the R-starts, Lemma 2 (a) gives the comparison in
$\varepsilon$-weighted averages for the acts she does not choose, and the plain form is the target of §3.

*The pooled instance in this world* (`PROOFS-LAWS.md` §7, "V (beta)"; `run.py`). There she reports the probability of the answer given all she sees and acts
by best response; her action values $r_p(b)$ are then exact conditional expectations of her reward given all she sees and the act, so (N1), (N2) hold on
every class she can see, and (X), (Fix) hold for any rate. On the class "the reference was taken, published value $v$" Lemma 2's conclusion holds; on its
subclass of R-starts, which she cannot see without the entry, her regret in the bet priced $\tfrac35$ is $\tfrac14$ against $\tfrac18$ for acting on his
price. With the entry she knows $T=1$ there and acts on his price.

**§5 (i).** Lemma 1 for $Q$ with the condition $K$ is the first claim; Lemma 2 (b) the second; neither has a hypothesis on $P$ or on his rule. For
$K$ = "he took $x$, and that is in her record before her prices are read": membership is fixed before her draw. In the persuasion instance (prior
$\tfrac13$; the word "good" always if good, half the time if bad) the best fixed act on "good" in the approval decision is to approve (posterior
$\tfrac12$, ties to approve) and on "bad" to reject: her regret is $\tfrac13$ per occasion, which is the best any fixed response to the word achieves, and $0$
under disclosure.

**§5 (ii), the first claim.** If "$a_k=x$" is in $\mathcal K_Q$ for each $x$, then so is the finite union "$a_k\ne0$", and its intersection with the recorded
condition "the reference was taken at $k$" is the set of R-starts, fixed before her draw. Theorem V's proof then runs with $K_v$ defined by that class and
(Pub), with no entry. $\square$ That her traders can read his choice where his choice reads his same-day securities about her is not shown anywhere; the
negative result cited on the page says such mutual reading fails pointwise.

**§5 (iv).** *His family contains hers.* Let $K^1,\dots,K^r\in\mathcal K_Q\cap\mathcal K_P$ partition the episodes, each a record atom fixed before his
draws, with (NE) for the loss families conditioned on a kind of start and on the class. `PROOFS-LAWS.md` §8 (b), with these classes for the configurations and
one configuration in force throughout, gives Theorems A and B on $\mathcal A\cap K^c$, $\mathcal R\cap K^c$ for each class with infinitely many starts. The
hypothesis is needed (the two-class instance there). *Her family contains his, with the same access.* (i) applies to each $K\in\mathcal K_P$ that is fixed
before her draw. If "$q_k=v$" is in $\mathcal K_Q$ at every occasion and her rate is $\varepsilon$ throughout, Lemma 2 (b) on those classes gives, over any
class of hers $K$, $\limsup_n\langle\mathrm{Reg}-\mathrm{Reg}^\delta\rangle^K_n\le\varepsilon(1-\tfrac1m)$ with no hypothesis on him. $\square$

## 7. Trickery and pressure

**The coordinate $\mathrm{Reg}_j$ is the same on both readings.** $\mathrm{Reg}=\max_bu(b,y)-u(c,y)$ involves neither $p$ nor $p'$. The two readings of an
occasion differ in which price is recorded as her belief, hence in the belief coordinates ($\lambda(p',y)$ against $\lambda(p,y)$) and in $L^x$
($0$ against $(r_p(a^*(p))-r_p(c))/D$); `PROOFS-LAWS.md` §9 gives the difference of their expected totals as the expected third term. *The inverse case*
(there: the answer has probability $\tfrac34$, her judgment $\tfrac14$ is moved to act as $\tfrac34$ would): $\mathrm{Reg}$ falls from $\tfrac34$ to
$\tfrac14$ in expectation; read as moved action values the belief coordinates are those of the unmoved $\tfrac14$; only $L^x=\tfrac12$ registers it.

**Proposition T.** $v(b)-r_p(b)=u(b,0)+\Delta(b)p_b-u(b,0)-\Delta(b)p=\Delta(b)(p_b-p)$. For the average: on the cell $K_{b,a}=K\cap\{c=b,a^*(p)=a\}$ the
third term is $(y-p)g$ with $g=\Delta(a)-\Delta(b)$ constant, and $(y-p)g=(y-p_b)g+(p_b-p)g$. By hypothesis $\sum_{k<n,k\in K_{b,a}}(y_k-p_{b,k})=o(|K_{b,a}
\cap[0,n)|)$ when the cell is infinite and is bounded otherwise; sum over the finitely many cells and divide by $|K\cap[0,n)|$. $\square$ The condition
"$a^*(p)=a$" is read from her price of the day; like (N2) it is a hypothesis, not an instance of Lemma 1.

**Arbitrage on average.** (a) $\sum_{k<n,k\in K}(y_k-p_k)=o(N_n)$ (Lemma 1 for $p$ on $K$) and, for each $b$,
$\sum_{k<n,k\in K,c_k=b}(y_k-p_{b,k})=o(N_n)$. Subtract the sum over $b$ of the second from the first:
$\sum_{k<n,k\in K}(p_{c_k,k}-p_k)=o(N_n)$. (b) On $K\subseteq\{a^Q=b\}$ with rate $\varepsilon$, $b$ is taken with probability $\theta$ given
$\mathcal G_k$, and $y_k,p_k,p_{b,k}$ are $\mathcal G_k$-measurable; by the sampling lemma $\sum_{k<n,k\in K,c_k=b}(y_k-p_{b,k})=\theta\sum_{k<n,k\in
K}(y_k-p_{b,k})+o(N_n)$, so $\sum_{k<n,k\in K}(y_k-p_{b,k})=o(N_n)$; with Lemma 1 for $p$ on $K$, $\sum_{k<n,k\in K}(p_{b,k}-p_k)=o(N_n)$. If
$p_b-p\ge\eta$ on all of an infinite $K$ the sum is at least $\eta N_n$: a contradiction. $\square$ *Not pointwise* (`run.py`): a fair answer, $p=\tfrac12$, and $p_b$
alternating $\tfrac34,\tfrac14$ have every signed mean error $0$ on the class and $|p_b-p|=\tfrac14$ at every occasion; a trader who reads the alternation
is what removes it.

## 8. Richer questions

**The mean.** Acts $a_0,\dots,a_n$ with $u(a_i,Y)-u(a_{i-1},Y)=c_i(Y-\theta_i)$, $c_i\ge0$, $\theta_1<\dots<\theta_n$ (the upper envelope of finitely many
affine functions, in the order of its pieces); $a^*(x)=a_i$ for $x\in(\theta_i,\theta_{i+1}]$, $a_0$ for $x\le\theta_1$. The best act in hindsight is
$a^*(Y)$, so $\mathrm{Reg}_u(\mu,Y)=u(a^*(Y),Y)-u(a^*(\mu),Y)$ is the sum of $c_i(Y-\theta_i)$ over $i$ with $\mu\le\theta_i<Y$ if $\mu<Y$, and of
$c_i(\theta_i-Y)$ over $i$ with $Y\le\theta_i<\mu$ if $Y<\mu$: that is $\sum_ic_iS_{\theta_i}(\mu,Y)$, since $(Y-\theta)_+\mathbf 1[\mu\le\theta]$ is
$Y-\theta$ exactly when $\mu\le\theta<Y$, and $(\theta-Y)_+\mathbf 1[\mu>\theta]$ is $\theta-Y$ when $Y<\theta<\mu$ and $0$ at $\theta=Y$. $\square$ The cited
elementary score at level $\tfrac12$ is $\tfrac12|y-\theta|$ for $y\le\theta<x$ or $x\le\theta<y$ and $0$ otherwise: $\tfrac12S_\theta$. *G1:* each
$S_\theta$, $\theta\in\Theta$, is the regret of the two-act decision "enter the bet paying $Y-\theta$, or pass", ties to pass; with the representation, the
proof of `PROOFS-LAWS.md` §4 runs. *Theorems A, B:* $S_\theta\in[0,1]$ is a settled coordinate; B's inheritance is the non-negative combination with
$\kappa=\max_ic_i/w_{\theta_i}$. *G3:* under (Fac) $\mu$ is independent of $Y$ given the action and $\mathbb EY$ is the same under each, so
$\mathbb ES_\theta=\mathbb E(Y-\theta)_+P(\mu\le\theta)+\mathbb E(\theta-Y)_+P(\mu>\theta)=\mathbb E(Y-\theta)_++P(\mu>\theta)(\theta-\mathbb EY)$, the law of
$Y$ being the same under both actions; the difference between an action and the reference is $(q^x_\theta-q^0_\theta)(\theta-\mathbb EY)$. *The endpoint
pair fails:* the regret of "enter the bet paying $Y-t$ exactly when $\mu>\theta$" is $(Y-t)_+\mathbf 1[\mu\le\theta]+(t-Y)_+\mathbf 1[\mu>\theta]$, convex and
not affine in $t$ for a non-binary $Y$ ($Y=\tfrac12$, $\mu\le\theta$: $(\tfrac12-t)_+$ at $t=\tfrac14,\tfrac12,\tfrac34$ is $\tfrac14,0,0$).

**The quantile.** The cited score is $1-\alpha$ if $y\le\theta<x$, $\alpha$ if $x\le\theta<y$, $0$ otherwise, $x$ her $\alpha$-quantile. Put
$z=\mathbf 1[Y>\theta]$ and $\pi_\theta$ her price of $z$; $x>\theta$ iff $\pi_\theta>1-\alpha$. Then the score is $t\,\mathbf 1[\pi_\theta>t,z=0]+(1-t)\mathbf
1[\pi_\theta\le t,z=1]$ at $t=1-\alpha$: the threshold-bet loss of the question $z$ at threshold and price $t$, a belief coordinate where $t$ is on the grid.

**Finitely many answers.** Bits $B_1,B_2$ fair and independent; the state is the pair. Decision: guess whether $B_1=B_2$, payoff $1$ if right. Reference: she
is told whether they are equal; her prices of the four states are $\tfrac12,0,0,\tfrac12$ or $0,\tfrac12,\tfrac12,0$; she is right, regret $0$. His action:
she is told nothing; prices $\tfrac14$ each; regret $\tfrac12$. Her price of "$B_1=1$" and of "$B_2=1$" is $\tfrac12$ in every case, so every belief
coordinate of the two bits has the same value under both. $\square$ With the question "$B_1=B_2$" protected the action is charged; the family must name it.

## 9. What is proved, and what is not

Proved here: Lemma 2 from (X), (Fix), (N1), (N2), with the two instances; Lemma 3 (a); Corollary I1′; Proposition II′; Theorem B (a), (c); Proposition L under
(Excl); Theorem V from Theorem A, Lemma 2 and balance; §5 (i), the first claim of (ii), and (iv) under the hypotheses named; the invariance of the regret
coordinate; Proposition T; arbitrage on average; the representation for a mean with G1, G3 and the inheritance; the quantile reduction; the instances. **Line
V by the new route: proved, given Lemma 2's hypotheses on her; the condition that she can pick out his explorations into the reference is still needed, as
membership of a class, and the pooled instance shows it.** Not proved: (N2) from any list of traders; Lemma 2's plain form at a vanishing rate; (Coh) on any
day or in the limit; that the merged Theorem A covers acts beyond the reading of §1; (NI); anything pointwise; anything for a generated run beyond the merged
notes.
