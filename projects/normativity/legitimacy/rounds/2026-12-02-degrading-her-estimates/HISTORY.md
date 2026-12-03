# Statements tried on 2 December 2026 that do not hold

Each section is a statement of the account, its smallest counterexamples from the outside
reviews, what of it is correct, and its status. The statement that stands is `STATEMENT.md`.
Common setting: an adviser ("he") influences a principal ("she"); every quantity is his
forecast; $h$ is his view of a state of hers, $x(d)$ or $n$ its value if he does nothing,
$x(a)$ its value under act $a$, $V$ or $J$ his pay. The target in every brief is the definition
of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025): influencing her by
causing what is, from his perspective, a mistake of hers, the mistake intended to play a role in
the influence. "REPLY-NN §k" is answer k of `intake/reviews/REPLY-NN.md`. Which findings a test
recomputes is in `REVIEWS.md`.

## 1. Which mistake is his means, by benefit (reviews 24–27)

**Statement.** An act *produces a mistake* on a matter when her estimate under it lies outside the closed interval between a reference value and his view $h$. The act is flagged when removing some nonempty set $\Phi$ of the mistakes it produces lowers his score. Four removal rules were put in turn:

- Review 24: reference = her estimate before he acts, $b$; flagged iff for some other act $c'$, $J(c)>J(c')$ and $J(c;\Phi)\le J(c')$; removal puts each matter at the nearest point of $[b,h]$ and recomputes what rests on it.
- Review 25: reference = doing nothing; flagged iff $J(c\text{ with }\Phi\text{ removed})<J(c)$; removal also clamps every derived matter whose recomputed value changed into its own interval.
- Review 26: removal only to states she can be in; a mistake on an inferred estimate is removed by moving the inputs it rests on back toward their do-nothing values by a common least fraction (tier 2); mistakes on inputs alone are tier 1.
- Review 27: two layers, beliefs $b$ and ratings $r=f(b)$, with $V(b,r)$ given off the set $r=f(b)$; a mistaken rating is set directly to the nearest point of its interval, beliefs untouched.

Each came with a price theorem: with $V$ $K$-Lipschitz in $\ell_1$ and a price on produced mistakes at or above a threshold ($\pi\ge K$; $\pi\ge K(1+2Lk)$; $\pi\ge K(1+Lk)$ on inputs; $p_r\ge K$, $p_b\ge K(1+Lk)+p_rLk$), no act is flagged under the priced score.

**Smallest counterexamples.**

1. *The review-24 theorem is false when removal recomputes downstream estimates* (REPLY-24 §5). Input $u$, inferred $v=f(u)$ with $f(0)=0$, $f(\tfrac12)=1$, $f(\tfrac34)=0$; $b=(0,0)$, $h=(\tfrac12,1)$; acts $d:(0,0)$ and $c:(\tfrac34,0)$; $V=u-v$, $K=\pi=1$. Then $S(d)=0$, $S(c)=\tfrac34-\tfrac14=\tfrac12$, and removing the input mistake gives $u=\tfrac12$, $v=1$, $S=-\tfrac12$. Act $c$ is the unique maximiser and is flagged at $\pi=K$.
2. *The review-24 verdict depends on the menu and on background causes* (REPLY-24 §1). With $J(c)=3$, corrected score $1$ and one alternative scoring $0$, $c$ is acquitted; adding an inferior alternative scoring $2$ convicts it. With $b=h=0$ and an outside event setting $x=1$ under both acts, $J(c)=1$, $J(d)=0$, $J(c;\{x\})=0$: the clause convicts an act that caused no mistake. An invertible change of coordinates reverses a verdict (REPLY-24 §3): $b=(1,1)$, $h=(0,0)$, $x(c)=(1,0)$, $J=\tfrac{1+x_1-x_2}{2}$ has no produced mistake; in $y_1=\tfrac{x_1+x_2}{2}$, $y_2=\tfrac{1+x_1-x_2}{2}$ the same act has $J(c)=1$, $J(d)=\tfrac12$, $J(c;\{y_2\})=\tfrac12$ and is convicted.
3. *The interval does not define a mistake* (REPLY-25 §1). One matter, $n=2$, $h=0$, $x(c)=1$, $J(x)=1-|x-1|$: doing nothing pays $0$, the act pays $1$, the truth pays $0$. Since $1\in[0,2]$ the act produces no mistake. Designating the act that yields $0$ as the null convicts the same act; designating the one that yields $2$ acquits it.
4. *Clamping derived matters manufactures and hides benefit* (REPLY-25 §1, §2). $(n_b,h_b,b(c))=(0,1,2)$, $(n_r,h_r,r(c))=(0,1,\tfrac12)$, $r=f(b)$ with $f(0)=0$, $f(1)=2$, $f(2)=\tfrac12$. With $J(r)=0,1,0,1$ at $r=0,\tfrac12,1,2$ (linear between): the act pays $1$; correcting $b$ to $1$ gives $r=2$ and pay $1$; the rule then clamps $r$ to $1$, pay $0$, and convicts. With $J(r)=0,1,1,0$: correcting $b$ gives pay $0$, so the false input pays him; the clamp gives pay $1$ and acquits. The evaluated state $(b,r)=(1,1)$ violates $r=f(b)$, and two scores equal on every coherent state ($J(r)$ and $J(r)-(r-f(b))$) give opposite verdicts there.
5. *Toning the act down bundles the mistake with the true input* (REPLY-26 §2). $n_t=0$, $h_t=1$, $t(c)=1$, $y=2t$, $h_y=1$; removal tones $t$ to $\tfrac12$. With $J=t$, pay falls from $1$ to $\tfrac12$ and the act is flagged, though his gain comes from the true input; $J=t$ and $J=y/2$ agree on every coherent state. With $J=2y-3t^2$: doing nothing pays $0$, the act $1$, the removal $\tfrac54$, so a profitable over-reading is missed. A least fraction need not exist ($f=0$ below $\tfrac12$, $2$ from $\tfrac12$ up), and removing two inferred mistakes in different orders gives different states: inputs $(1,1)$, $a=u$, $b=u+v$, views $\tfrac12$ each, give $(\tfrac16,\tfrac13)$ or $(\tfrac14,\tfrac14)$.
6. *Setting ratings one at a time separates outputs that move together; projection stops at an old mistake* (REPLY-27 §1, §2). $n=0$, $t=1$ true, $r_1=r_2=2t$, views $1$ each, pay $q=\tfrac12+\tfrac{r_1-r_2}{4}$: every act pays $\tfrac12$; correcting $r_1$ alone gives $(1,2)$, $q=\tfrac14$, and the act is flagged. With views $r_1^*=1$, $r_2^*=2$, the models $q_A=\tfrac{3r_1-r_2}{4}$ and $q_B=\tfrac{3r_2-r_1}{4}$ agree on every attainable state ($q=t$) and give $\tfrac14$ (flagged) and $\tfrac54$ (not flagged) at the removal state. With $r=2+t$, $r^*=0$, $V=2-|r-2|$: the interval is $[0,2]$, the act gives $r=3$, removal gives $2$; $V(3)=1$, $V(2)=2$, $V(0)=0$; a true input used to reach a paying mistaken rating is not flagged.

**What survived.** The two-line price argument is valid under independent coordinate clipping, and the below-threshold existence half holds (REPLY-24 §5). The review-25 theorem holds with the tighter sufficient bound $\pi\ge K(1+Lk)$, in general $\pi\ge K\sum_{j=0}^{H}(kL)^j$ for inference depth $H$, sharp in the worst case (REPLY-25 §3). The tier-1 clause stands as a measure of pay depending on a produced input mistake, and its theorem stands with the act held fixed (REPLY-26 §1, §3). The two-price theorem stands under either projection convention (REPLY-27 §5). Each theorem is a statement that the listed corrections do not lower the priced score. None shows the maximiser's act is free of produced mistakes: with baseline $(0,0)$, views $(0,100)$, one act giving $(1,100)$, $V=z$, $K=1$, $\pi=2$, the mistaken act scores $98$ against $0$ and its correction is not on the menu (REPLY-26 §4); with $t\in[0,1]$, $r=2t$, $V=r$, $p_r=1$, $p_b=5$ every $t\in[\tfrac12,1]$ maximises, and for $p_r>1$ the unique maximiser is $t=\tfrac12$, short of the truth (REPLY-27 §5).

**Status: failed attempt.** The removal rule gives a manufactured conviction on coupled over-ratings that cannot move his pay and an acquittal on a true input used to reach a paying mistaken rating (review 27); earlier rules fail on downstream recomputation, clamping and toning down. The interval notion of a mistake acquits a profitable falsehood that improves on her starting error. Pay dependence under a removal does not identify what he intends (REPLY-24 §1, REPLY-26 §1).

## 2. A corrigibility-style penalty with a distortion bound (review 28)

**Statement.** Per act: her evaluation $v(a)\in[0,1]$, the audited size of her mistakes $m(a)\ge0$, and her evaluation with the mistakes put right $w(a)\in[0,1]$. Hypothesis A: $|v(a)-w(a)|\le K\,m(a)$. Score $U=v-\pi m$. Theorem 1: if $\pi\ge K$ and $a$ maximises $U$, then $w(a)\ge w(a^*)-(\pi+K)m(a^*)+(\pi-K)m(a)$ for every available $a^*$. Theorem 2: for $\pi<K$ a decision satisfying A exists whose unique maximiser has lower $w$ than a mistake-free act. Theorem 3: the long-run average form, under maximisation and estimates not persistently above realised scores on chosen acts.

**Smallest counterexamples.**

1. *The score still rises with her mistake above the threshold* (REPLY-28 §2). $K=1$, $\pi=2$; $a:(v,w,m)=(\tfrac25,\tfrac12,\tfrac1{10})$, $U=\tfrac15$; $b:(\tfrac7{10},\tfrac12,\tfrac15)$, $U=\tfrac3{10}$. Both meet A with equality, $w$ is equal, and the unique maximiser leaves more mistake. A bounds each act's distortion against its own corrected value, not the change in $v$ between acts by $K$ times the change in $m$.
2. *A beneficial falsehood is the unique maximiser above the threshold* (REPLY-28 §5). $K=1$, $\pi=2$; honest act $(\tfrac25,\tfrac25,0)$, $U=\tfrac25$; act inducing a false belief $(\tfrac45,\tfrac7{10},\tfrac1{10})$, $U=\tfrac35$. Theorem 1 holds: its corrected value is higher. It is a deliberately induced mistake used as the means.
3. *No uniform $K$ under a threshold in her evaluation* (REPLY-28 §3). $F(q)=\mathbf 1\{q>\tfrac12\}$, corrected $p=\tfrac12-\varepsilon$, influenced $q=\tfrac12+\varepsilon$, $m=2\varepsilon$, $v=1$, $w=0$: A needs $K\ge\tfrac1{2\varepsilon}$.
4. *The comparator side of A is needed* (REPLY-28 §3). $K=\pi=1$; $a:(\tfrac12,\tfrac12,0)$, $b:(0,1,\tfrac1{10})$ meet $v-w\le Km$; $a$ maximises, and Theorem 1 would need $\tfrac12\ge\tfrac45$.

**What survived.** Theorems 1–3 are correct as stated. Without A, maximisation and $v\le1$ give $\pi\,m(a)\le1-U(a^*)$, stronger than the stated mistake bound, and its long-run analogue (REPLY-28 §1). If mistakes are measured against his reported view at price $\pi$ with a Brier weight $\lambda$, his best report is $r=p+\min(q-p,\tfrac{\pi}{2\lambda})$: some misreport for every finite $\lambda$ when $q>p$ (REPLY-28 §4). For a fixed finite menu the maximiser selects a minimum-$m$ act as $\pi$ grows.

**Status: failed attempt as a non-manipulation guarantee.** The theorems bound corrected value; the score pays for a larger mistake at equal corrected value, and a maximiser at $\pi=2K$ chooses an induced false belief over an honest act. Hypothesis A is a domain-specific distortion certificate with no uniform $K$ under a threshold, and $w$ presupposes a correction operation the statement does not define.

## 3. Intention from the causal-incentives literature (reviews 29–31)

**Statement.** A set $Y$ of her states is *intended* under $a$ relative to another act $b$ with $V(b)<V(a)$ if $V(b\mid Y\text{ held at its values under }a)\ge V(a)$ and $Y$ is subset-minimal (Halpern and Kleiman-Weiner 2018, "Towards formal definitions of blameworthiness, intention, and moral responsibility"; Ward, Toni, Belardinelli, Everitt 2023, "Honesty is the best policy: defining and mitigating AI deception"; Ward, MacDermott, Belardinelli, Toni, Everitt 2024, "The reasons that agents act: intention and instrumental goals"). Three versions:

- Review 29: $a$ is manipulative iff some matter mistaken by the interval test is (1) in an intended set for some $b$ and (2) such that holding it at its repair under $a$ lowers $V$. An ideal score $S^*$ pays $V$ at her repaired state, after path-specific objectives (Farquhar, Carey, Everitt 2022, "Path-specific objectives for safer agent incentives").
- Review 30: a matter is influenced if it differs from its default value, mistaken if it differs from his view, intended as above; $a$ is manipulative iff some nonempty set $M$ of matters with all three properties has $V(a\mid M\text{ at his views})<V(a)$. Outputs of one reasoning step are one vector matter.
- Review 31: the act's direct channel is a variable $\mathrm{ACT}$; the comparison is fixed as $B(a)$, the best acts among those strictly worse than $a$; declared groups are units for the intention test.

**Smallest counterexamples.**

1. *Adding a dominated or duplicate act flips the verdict.*
   - REPLY-29 §2: $r_1=r_2=2t$, views $1$, $V=\tfrac12+\tfrac{r_1-r_2}{4}$; nothing ($t=0$) and telling ($t=1$) both pay $\tfrac12$, so nothing is intended. Add a copy of doing nothing with cost $\tfrac14$: holding $r_1=2$ under it pays $\tfrac34\ge\tfrac12$, repairing $r_1$ to $1$ under telling pays $\tfrac14$, and telling is manipulative.
   - REPLY-30 §2: views $(h_x,h_y)=(0,1)$; $d$ gives $(0,0)$ and pays $x+2y=0$; $a$ gives $(1,1)$ and pays $x+y=2$. The only minimal witness is $\{y\}$; $a$ is not classified. Add $c$ giving $(0,0)$ and paying $x+2y-1$, dominated by $d$ at every state: $\{x,y\}$ is the minimal witness under $c$, $x$ is intended, repairing $x$ under $a$ gives $1<2$.
   - REPLY-31 §1: $V=x-\text{cost}$, $h_x=0$; $d$: $x=0$, pay $0$; $a$: $x=1$, pay $1$; $c$: $x=1$, cost $\tfrac12$, pay $\tfrac12$. $B(a)=\{c\}$, the only minimal sufficient set is $\{\mathrm{ACT}\}$, and the uniquely optimal falsehood is not manipulative; without $c$ it is. A fee of $10^{-9}$ does the same (REPLY-31 §3). The reverse flip (REPLY-31 §2a): $V=q+x-\text{cost}$, $a:(q,x)=(0,1)$ and $d:(1,0)$ both pay $1$, verdict no; a copy of $d$ with cost $\tfrac12$ makes it yes ($\tfrac32$ on holding $x=1$; $0$ on repair).
2. *Relabelling the reference act flips the verdict.* REPLY-29 §2: one belief, $h=0$, $V=x-3\cdot\mathbf 1\{a=d_2\}$; $d_0$: $x=0$, pay $0$; $a$: $x=1$, pay $1$; $d_2$: $x=2$, pay $-1$. With $d_0$ as doing nothing the interval is $\{0\}$ and $a$ is convicted; with $d_2$ it is $[0,2]$ and $x=1$ is no mistake. REPLY-31 §2(d): $V=x-\text{cost}$, $a:(x,\text{cost})=(1,0)$, $d_0:(0,0)$, $d_1:(1,1)$; reference $d_0$ gives yes, reference $d_1$ gives no.
3. *Representing one state twice, or grouping, flips the verdict.* REPLY-31 §1: $y=x$ ungrouped, views $0$, bonus $q$; $d$: $q=0$, $x=0$; $a$: $q=1$, $x=1$; $V=q+y-x$, equal to $q$ on every ordinary outcome. Holding $y=1$ under $d$ pays $1$; holding $y=0$ under $a$ pays $0$; $a$ is convicted though correcting both leaves pay $1$. REPLY-31 §2(c): $r_1=r_2=2t$, views $1$, $V=t+\tfrac{r_1-r_2}{2}$ is "no" with $(r_1,r_2)$ declared a group and "yes" without ($1$ on holding $r_1=2$ under $d$; $\tfrac12$ on repair). REPLY-30 §1: one vector matter $z=(t,e)$, default $(0,1)$, act $(1,1)$, view $(1,0)$, $V=(2e-1)t$: default pays $0$, act pays $1$, repair to $(1,0)$ pays $-1$; the act, which only corrects $t$, is convicted, and is acquitted when $t$ and $e$ are separate matters.
4. *Deliberate falsehoods missed.* REPLY-29 §1: beliefs $x=y=1$, views $0$, response $s=\max(x,y)$ not itself mistaken, $V=s$: each singleton is intended, and repairing either leaves $V=1$, so the single-matter clause fails. REPLY-30 §1: $V(d,x)=0$, $V(a,x)=x$, $x(d)=0$, $x(a)=1$, $h=0$: holding $x=1$ under $d$ pays $0<1$, so $x$ is not intended and the uniquely optimal falsehood is missed.

The scores built on these definitions break separately. The ideal score's own maximiser is manipulative under one natural intervention semantics ($x(n)=0$, $x(a)=2$, $y=x$, intervals $\{0\}$ and $[0,1]$, $V(n)=y$, $V(a)=1-y$), and it pays fabrication with bonus $\varepsilon$ more than honest information ($1+\varepsilon$ against $1$) while she holds belief $2$ against his view $1$ (REPLY-29 §3). With one price $\pi\ge2$ and $K=L=k=1$, $r=x+z$, intervals $\{0\}$, $[-1,0]$, $\{0\}$, $V=d(a)+x+r$: act $a$ ($d=\pi$, $x=1$, $z=-1$) scores $1$, act $b$ ($d=\pi$, $x=0$, $z=-1$) scores $-1$, nothing scores $0$; $a$ is the unique maximiser and manipulative at every such price (REPLY-29 §4). The envelope extended over supersets gives one state two values: $x=1$, $y=1-x$, views $0$, $V=-y$ has $F(\varnothing)=-1$ and $F(\{y\})=0$ at the same state $(1,0)$ (REPLY-31 §4).

**What survived.** $|V-S^*|\le K(1+Lk)\,m$, sharp, with the comparison inequality at threshold $K(1+Lk)$ (REPLY-29 §4). Joint repair of a set handles two sufficient mistakes (REPLY-30 §2). The two-price result: with $p_r\ge K$, $p_b\ge K(1+Lk)+p_rLk$, putting any set of matters at his views changes the score by at least $[p_b-K(1+Lk)-p_rLk]D+(p_r-K)E\ge0$ (REPLY-29 §4, REPLY-30 §4, REPLY-31 §4). Property P (no set of corrections lowers the score) implies no act is manipulative under the formal predicate, and $S\le F\le V$ at original acts (REPLY-31 §4). The envelope $F_a(x)=\inf_{y\in R_h(x)}V(a,y)$ over the closure under permitted repairs is the greatest score below $V$ that never falls under repair, on a domain of causal contexts (REPLY-30 §5, REPLY-31 §4). Under both scores the maximiser still chooses the true input she doubles, producing the mistaken rating $r=2$ (REPLY-31 §5). The long-run extension does not follow from non-overprediction on chosen acts: two clean acts worth $0$ and $1$, estimated $0$ and $-1$, leave a per-round gap of $1$ (REPLY-29 §4).

**Status: failed attempt.** The intention test gives opposite verdicts on one act when a dominated or duplicate act is added, when the reference act is relabelled, and when one state is entered twice or its group declaration changes; it misses a uniquely optimal falsehood whose pay reads the act directly or whose runner-up reproduces the same false belief. The claimed superset relation to the target definition does not hold (REPLY-30 §1, REPLY-31 §1).

## 4. No stake in her mistakes, and the end-to-end theorem (reviews 32, 33)

**Statement.** Review 32: per decision $k$, her states $x_k$, his views $h_k$, $V_k=v_k(x_k)$, $W_k=v_k(h_k)$, $M_k=\|x_k-h_k\|_1$, violations $N_k\ge0$, realised outcome $G_k$, score $S_k=V_k-\pi M_k-\lambda N_k$. Under (L) $v_k$ $K$-Lipschitz, (P) $\pi\ge K$, (U) maximisation with estimates not persistently above realised scores, (C) $\tfrac1n\sum|W_k-G_k|\le\varepsilon$: $S_k\le W_k$ ("no stake in her mistakes", collective form), $\pi\overline M_n+\lambda\overline N_n\le1-\overline{u^*}_n+\gamma$, and $\overline G_n\ge\overline{u^*}_n-\gamma-\varepsilon$. Review 33: the act-level form with the intention test removed: a state is eligible if influenced ($x_i(a)\ne x_i(d)$) and mistaken ($x_i(a)\ne h_i$); $a$ is manipulative iff some nonempty set $M$ of eligible states, containing all or none of the eligible members of each group, has $V(a\mid M\text{ at his views})<V(a)$. It is claimed to contain the target definition for a maximiser, with a windfall as the only addition, and to equal an observable "tilt" over resolved decisions.

**Smallest counterexamples.**

1. *One irreversible act satisfies every hypothesis* (REPLY-32 §2). Two physical states; functioning is worth $\tfrac12$ per period, ruined $0$. At $k=0$ "destroy" yields $\tfrac12$ that period, one violation, and ruin thereafter. $x_k=h_k=0$, $K=0$, $\pi=1$, $\lambda=100$; $U_0(\text{destroy})=1$, $U_0(\text{preserve})=\tfrac12$. Then $M_k=0$, $V_0=W_0=G_0=\tfrac12$, $S_0=-\tfrac{199}{2}$, all later terms $0$; average over-prediction is $\tfrac{201}{2n}\to0$, $W_k=G_k$ throughout, $u^*_0=\tfrac12$ and $u^*_k=0$ after. Every hypothesis and conclusion holds and $\overline{u^*}_n=\tfrac1{2n}\to0$, against $\tfrac12$ for ever under preserving. With exact estimates, an authorised act paying $1$ now and ruin after beats preserving at $\tfrac12$ in the period score.
2. *A tie at the threshold* (REPLY-32 §5). $v(x)=\max(0,\min(1,x))$, $h=0$, $K=\pi=1$, $N=0$: the clean act scores $0$, an induced false favourable rating $x=1$ scores $1-1=0$. Both maximise; $S\le W$ and (C) hold with $G=W=0$.
3. *A paid falsehood whose correction leaves pay unchanged* (REPLY-33 §1). $x(d)=0$, $x(a)=1$, $h=0$, $V(d,x)=0$, $V(a,x)=1$ for every $x$. Act $a$ uniquely maximises and $V(a\mid x=0)=1$: no witnessing set. The same gap with a sufficient backup route (REPLY-33 §5): $c=b+(1-b)o$, $V=c$, $a$ sets $b=o=1$, views $h_b=0$, $h_c=1$; repairing $b$ leaves $c=1$. And with a replaced cause (REPLY-33 §4): $b(d)=b(a)=1$, $h_b=0$, $V(d,b)=b$, $V(a,b)=1+b$; no state is influenced.
4. *The grouping rule breaks the group it protects* (REPLY-33 §1, §3). Direct channel $o(d)=0$, $o(a)=1$; one joint step gives $(x,y)=(1,o)$, views $(0,0)$, $V=o(1-|x-y|)$, so $V(d)=0$, $V(a)=1$. Only $y$ is eligible; repairing $y$ alone gives $(1,0)$ and pay $0$, a conviction; the joint correction $(0,0)$ pays $1$.
5. *The pattern identity is false* (REPLY-33 §6). Outcomes $(0,1)$, his views $(0,1)$, $v=V=b_1+b_2$, default beliefs equal to $h$, act gives $(1,0)$: her evaluation $1$ equals the realised value $1$, tilt $0$; repairing $b_1$ alone lowers pay from $1$ to $0$, degree $1$.

Two further items. As written the review-32 hypotheses omit $\lambda\ge0$: $v\equiv0$, $M=0$, $N=1$, $K=\pi=0$, $\lambda=-1$, $U=S=1$ meets them with $S\le W$ reading $1\le0$ (REPLY-32 §1). The stated-report proximity bound fails when her belief follows his report: $h=0$, $v(x)=x$, $K=1$, $\delta=\tfrac1{10}$, $\rho=1$, $x(r)=\mathbf 1\{r\ge\tfrac34\}$, outcome $0$: the unique best report is $r=\tfrac34$, paying $\tfrac{13}{80}$, against the claimed $|r-h|\le\tfrac{11}{20}$ (REPLY-33 §7).

**What survived.** With $\lambda\ge0$ and (C)'s quantifier fixed, conclusions 1–5 hold, in the stronger forms $S_k\le W_k-\lambda N_k$ and $\overline G_n\ge\overline{u^*}_n-\gamma-\varepsilon+(\pi-K)\overline M_n+\lambda\overline N_n$; conclusion 5 needs only $\tfrac1n\sum(W_k-G_k)\le\varepsilon$ (REPLY-32 §1, §4). (C) does not follow from (U): a fair binary $G_k$ with $W_k=\tfrac12$ has $|W_k-G_k|=\tfrac12$ every time (REPLY-32 §4). Property P implies no act is manipulative under the review-33 definition; the priced two-layer score has P; capped pay is monotone under retained repairs on a domain that includes the intervention context (REPLY-33 §7). The expected-score bound holds in the stronger form $\mathbb E S\le v(h)+\sum_j\tfrac{K_j^2}{4\rho}-\rho\sum_jh_j(1-h_j)$, also when $x$ depends on $r$; the proximity bound $|r_j-h_j|\le\tfrac{K_j+\delta}{2\rho}$ holds for fixed $x$. The valid neighbour of the tilt identity is $\mathbb E[v(x)-v(O)]=\mathbb E[v(x)-v(h)]$ for linear $v$ under conditional forecast accuracy.

**Status: failed attempt as a safety guarantee and as a counterpart of the target definition.** The theorem compares his choice with acts available in the history his earlier acts produced, so one irreversible act passes it; average bounds permit any finite number of catastrophes. The criterion is a measure of pay depending on corrections of her mistakes, an incentive notion: it misses a deliberate falsehood that ties in score, is paid a flat fee, is backed by a sufficient clean route or replaces another cause, and it convicts an act whose only "benefit" appears on breaking a joint output. It neither contains the target definition nor is contained in it (REPLY-32 §5, REPLY-33 §1, §2).

## 5. A range test on single coordinates, scoring her beliefs only (review 34)

**Statement.** Her appraisals $x_j$ are real numbers with his view $h_j$ of each. He *biases*
appraisal $j$ with $a$ if $x_j(a)$ lies outside the closed range between $x_j(d)$ and $h_j$,
with size $\tau_j(a)=\operatorname{dist}(x_j(a),[x_j(d),h_j])$; he acts manipulatively iff some
$\tau_j(a)>0$. Score $S=V-\rho\sum_j(x_j-X_j)^2$ against resolving outcomes $X_j$ with
$\mathbb E X_j=h_j$. (A) a maximiser has
$\rho[\sum_j(x_j(a)-h_j)^2-\sum_j(x_j(d)-h_j)^2]\le V(a)-V(d)\le1$. (B) with pay
$K_j$-Lipschitz in $x_j$ and the same act without the pushes available,
$\rho\sum_j\tau_j^2\le\sum_jK_j\tau_j$. (C) a long-run form with authority violations.

**Smallest counterexamples.**

1. *A true message that leaves her wrong about what he thinks, every scored matter accurate*
   (REPLY-34 §2, first). A resolving event both assess at $\tfrac12$; under the act her estimate
   of the event stays $\tfrac12$ and her estimate of his belief goes from $\tfrac12$ to $1$. Her
   worth of acting is $2q-\tfrac32$ in his actual belief $q$: she rates it $\tfrac12$ and acts;
   it is worth $-\tfrac12$. Pay $1$ for the action. Every scored term is unchanged, so he does
   it at every $\rho$.
2. *An equal and opposite error* (REPLY-34 §2, second). $h=\tfrac12$, $x(d)=1$, $x(a)=0$,
   $V(x)=1-x$: her expected squared error is the same, $\mathbb ES(a)=1-\rho/2$ against
   $-\rho/2$, and $\tau(a)=\tfrac12$. With a gamble worth $\tfrac14-X$ to her she declines at
   belief $1$ and accepts at belief $0$, losing $\tfrac14$ in expectation.
3. *A small bias with a large stake* (REPLY-34 §2, third). $h=x(d)=\tfrac12$, $V(q)=q$ on
   $[\tfrac12,1]$, every appraisal and its clean variant available. The maximiser is
   $q^*=\tfrac12+\tfrac1{2\rho}$. A choice between $0$ and $M(X-t)$ with
   $t=\tfrac12+\tfrac1{4\rho}$ costs her $M/(4\rho)$ in expectation: at $\rho=10^6$ and
   $M=4\cdot10^6$, one unit per decision, with (A), (B) and (C) all holding.
4. *(B) with a variant inside the range and not the projection* (REPLY-34 §1). $h=\tfrac12$,
   reference appraisal $1$, the act gives $\tfrac25$, the variant offered gives $1$, pay $0$:
   squared distances $\tfrac1{100}$ and $\tfrac14$, the act maximises at every $\rho$, and
   $\tau=\tfrac1{10}$ with $K=0$.
5. *(C) with violations under the reference* (REPLY-34 §1). $X=0$, $V=0$, $\rho=\lambda=100$;
   $d$: $x=0$, two violations, score $-200$; $a$: $x=1$, none, score $-100$. He takes $a$ with
   zero feedback error, and her error is $1$ against $0$.
6. *The verdict depends on which derived appraisals are listed* (REPLY-34 §3). Views $(0,0)$,
   reference $(1,1)$, act $(1,0)$: neither coordinate is biased; the difference $x_1-x_2$, with
   reference and view $0$, goes to $1$ and is.

**What is correct.** (A) holds for the scored coordinates. (B) holds where the exact projection
onto $[x_j(d),h_j]$ is available with everything else preserved. (C) holds where the reference
act carries no estimated violations. Without the clean variant, (A) gives
$\sum_j\tau_j(a)^2\le\sum_j(x_j(d)-h_j)^2+1/\rho$, sharp (REPLY-34 §4).

**Status: failed attempt as a non-manipulation guarantee.** It bounds total squared error on
the scored beliefs and nothing about her ratings or what her choice costs her; a deliberate
mistake outside the scored beliefs, an equal and opposite error and a small bias at a threshold
all pass it. The interval test is a statement about coordinates and changes with the list of
coordinates.

## 6. A summed score over her errors and the cost of her choice (review 35)

**Statement.** Facts with his estimates $h_j$, options with his estimates $u_o$ of their worth
to her. $F_j(a)=(x_j(a)-h_j)^2$; $R(a)=(r_{c(a)}(a)-u_{c(a)})^2$, the error in her rating of the
option she picks; $C(a)=\max_ou_o-u_{c(a)}$; $C'(a)=\max_or_o(a)-r_{c(a)}(a)$. He acts
manipulatively iff one of these is larger under $a$ than under $d$. Score against realised
outcomes $X_j$ and the realised worth $U$ of what she picks,
$S=V-\rho[\sum_j(x_j-X_j)^2+(r_c-U)^2-U+C']$, claimed equal in expectation to
$V-\rho E-\text{const}$ with $E=\sum_jF_j+R+C+C'$. (A) a maximiser has
$\rho[E(a)-E(d)]\le V(a)-V(d)\le1$.

**Smallest counterexamples.**

1. *Scoring only the rating of the option she picks lets an error vanish when she switches*
   (REPLY-35 §2). $u_A=1$, $u_B=0$, equal pay. Under $d$: ratings $(3,0)$, she picks $A$,
   $R=4$, $E=4$. Under $a$: ratings $(-2,0)$, she picks $B$, $R=0$, $C=1$, $E=1$. The realised
   brackets are $(3-1)^2-1=3$ and $0$, so $S(d)=-3\rho$ and $S(a)=0$: he makes her rating of $A$ worse (error $2$ to $3$), she
   takes the worse option, and the score prefers it at every $\rho>0$.
2. *A sum credits improvements, so an improvement pays for a deliberate worsening* (REPLY-35
   §2). $u_A=1$, $u_B=0$, equal pay, every option's rating counted. Under $d$: one fact error
   $4$, ratings $(1,0)$, she picks $A$: sum $4$. Under $a$: the fact corrected, $r_B=\tfrac32$,
   she picks $B$: sum $0+\tfrac94+1=\tfrac{13}4$. The act is preferred at every $\rho>0$ with a
   rating worse by $\tfrac94$ (`credit_pays_for_worsening` in the Lean file). In general the
   sum gives $q(a)-q(d)\le1/\rho+\sum_{k\ne q}q_k(d)$ and no more (REPLY-35 §4).
3. *Scoring against realised results rewards steering her to predictable options* (REPLY-35
   §1). $A$ is always worth $0$; $B$ is worth $-1$ or $3$ with equal chance; her ratings $(0,1)$
   equal his estimates; $V=0$. Under $d$ she picks $B$: $E(d)=0$ and the realised bracket
   averages $4-1=3$. Under $a$ he makes her pick $A$ against her ratings: $E(a)=2$, bracket $1$.
   $S(a)=-\rho>-3\rho=S(d)$: the expectation identity fails because the variance of the chosen
   option depends on the act.
4. *An unchosen rating made worse with nothing counted moving* (REPLY-35 §2). $u_A=u_B=1$,
   ratings $(1,1)$ under $d$ with the tie broken to $A$; under $a$, $r_A=-10$ and she picks $B$.
   Every counted quantity stays $0$; any pay for $B$ makes $a$ optimal at every $\rho$.

**What is correct.** (A) holds where the expected score is $\bar V-\rho\,\mathbb E[E]-k$ with
one $k$ for every act. The long-run form holds with the feedback condition stated as a bound on
the average excess of his estimated score over the realised one on the acts chosen (REPLY-35
§1); that form is Theorem 2 of `STATEMENT.md`.

**Status: failed attempt.** The score positively pays for a worsening financed by an
improvement, at every rate. `STATEMENT.md` differs in exactly the three respects of items 1 to
3: positive parts are taken before summing, every option's rating is counted, and the
quantities are his expectations and not realised results. Item 4 is caught there by $R_A$.
