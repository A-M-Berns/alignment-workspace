# The leakage is the harm: the four claims of the follow-up, and item 230

**Standing.** The sections follow §§2.2 to 2.5 of `prompts/2027-01-02-conduct-window-and-her-act/PROMPT-followup.md`; each opens with its verdict.
Marks: *Lean*, a kernel-checked declaration of `lean/Workspace/Deference/Contrib/LeakageHarm.lean` unless another file is named; *proved here*;
*paper*, in the merged note named; *reading*; *target*, not proved. Every exact number is recomputed by `run.py` (tags L2.2 to L2.5). **OP** is
`../2027-01-02-one-price-across-books/`, with its `PROOFS.md` (**OP-PROOFS**). Nothing here has been reviewed. Provenance `ci-only`. All names are
provisional.

**Notation.** One occasion, one yes-or-no claim with answer $y$. Her price is $p$ before his conduct and $Q$ after; $d=Q-p$; his conditional price
on the cell that occurs is $X$; $e=X-Q$. A bettor offers her a bet on the claim at odds $t$: she buys one unit if her price is above $t$, sells one
if below, nothing at $t$. Her position is $\operatorname{sgn}(p-t)$ before and $\operatorname{sgn}(Q-t)$ after, so it changes by
$h_t=\operatorname{sgn}(Q-t)-\operatorname{sgn}(p-t)$ (`hsw`), and its value by his book changes by $\Delta_t=h_t\,(X-t)$ (`dval`). The **leakage**
is $\ell=2|e|\cdot\mathbf 1[d\,e<0]$ (`lk`, `lk_eq_ite`). The guard's value of OP is $\varphi=(-d\,e)_+$; $\ell\,|d|=2\varphi$ (`lk_mul_abs`).

## 2.2 The static characterisation

**Verdict: true as dispatched, each part proved; the worst bet's loss is an infimum that no odds attain.**

**(a)** *(Lean: `dval_neg_iff`, `dval_ge`, `dval_approach`.)* Some odds have $\Delta_t<0$ if and only if $d\,e<0$. For every $t$, $\Delta_t\ge-\ell$. Where
$d\,e<0$, for every $\varepsilon>0$ some $t$ strictly between $p$ and $Q$ has $\Delta_t<-\ell+\varepsilon$.
*Proof.* Take $p<Q$; the other order is the reflection $x\mapsto-x$, and $p=Q$ has $h\equiv0$. Then $h_t=2$ on $(p,Q)$, $1$ at $t=p$ and at $t=Q$,
$0$ elsewhere. If $X\ge Q$, $X-t\ge0$ wherever $h_t>0$. If $X<Q$, then $\ell=2(Q-X)$, and for $t\in[p,Q]$,
$h_t(X-t)\ge2(X-t)\ge2(X-Q)$ when $X<t$, and $\ge0$ otherwise; at $t=Q-\varepsilon'$ above $\max(p,X)$ the value is $-\ell+2\varepsilon'$. At $t=Q$ it is
$-\ell/2$, so the infimum is not attained. $\square$
So the guard at tolerance zero says: **no bet on the claim, at any odds, is made worse by his book**, and the leakage is what the worst bet loses.

**(b) A positive tolerance admits worse bets** *(exact; Lean for the bound: `dval_guard`)*. $p=0$, $Q=\tfrac12$, $X=\tfrac14$: $\varphi=\tfrac18$, which
passes at $\tau=\tfrac18$; at odds $\tfrac38$, $\Delta=-\tfrac14$. In general $-\Delta_t\,|d|\le|h_t|\,\varphi$: under a tolerance $\tau$ the loss at
any odds is at most $|h_t|\,\tau/|d|\le2\tau/|d|$, and the $2$ is approached (same numbers, odds $\tfrac12-\varepsilon$: loss $\tfrac12-2\varepsilon$).

**(c) Squared error is the average bet** *(proved here; exact)*. $(p-y)^2-(Q-y)^2=2d\,(y-\tfrac{p+Q}2)=\int_0^1h_t\,(y-t)\,dt$: her gain in
squared-error score is the uniform integral over odds of the realised improvements of her bets. By his book it is nonnegative iff
$|Q-X|\le|p-X|$. So "ends no further from his price" is an average over bets: it is implied by the strict condition and does not imply it, and it
depends on the weighting. $X=\tfrac1{10}$, $p=\tfrac3{10}$, $Q=\tfrac1{1000}$: nearer his price, so better in squared error; in expected log
score by his book worse ($\tfrac Qp\bigl(\tfrac{1-Q}{1-p}\bigr)^9<1$).

**(d) The strict condition is not "more exploitable"** *(exact)*. The most a bettor holding his book expects to make against her at one price $q$,
one unit, is $|q-X|$. $p=0$, $X=\tfrac12$, $Q=\tfrac7{10}$: that falls from $\tfrac12$ to $\tfrac15$, and the bet at odds $\tfrac35$ is made worse by
$\tfrac15$. The condition is that no protected decision is made worse, not that she has become easier to profit from.

**(e) Several claims** *(proved here; exact)*. Her books $\mathbf p,\mathbf Q$ and his $\mathbf X$ are vectors; a combination $c$ is the claim
paying $c\cdot\mathbf y$, priced linearly. **No bet on any combination is made worse iff $\mathbf Q$ lies on the segment from $\mathbf p$ to
$\mathbf X$.** *Proof.* With $u=\mathbf Q-\mathbf p$, $v=\mathbf X-\mathbf Q$, by (a) the condition is $(c\cdot u)(c\cdot v)\ge0$ for all $c$. If
$u,v$ are linearly independent some $c$ has $c\cdot u=1$, $c\cdot v=-1$. If $v=\lambda u$ with $\lambda<0$, $c=u$ fails. Otherwise $u=0$, $v=0$ or
$v=\lambda u$ with $\lambda>0$, which is the segment. $\square$ It forbids honest disclosure about one of two claims: $\mathbf p=(\tfrac12,\tfrac12)$,
$\mathbf X=(1,1)$, $\mathbf Q=(1,\tfrac12)$: each claim alone has value $0$; the difference goes $0\to\tfrac12$ against his $0$, and the bet on it at
$\tfrac14$ loses $\tfrac12$. **Adopted:** the protected decisions are her bets on each guarded claim alone and the choices she actually faces
(`DECISIONS.md`, `2027-01-02--leakage-choices`).

## 2.3 The leakage is the harm

**Verdict: both directions hold, at sequence level in Lean, for a bettor whose compiled traders do not exploit his market. Both fail for a
forecaster calibrated only overall.**

**The setting** (that of `OnePriceAcrossBooks.his_resid`). Sampled occasions; a finite set of cells; a cell $c$ fixes her two grid readings
$p(c),Q(c)$ and whatever else the protocol records before the claim settles; exactly one cell is realised on each sampled occasion. For each cell,
his family of called-off bets on the claim given the cell: $X_k$ is its forecast at occasion $k$ (`TBet.forecast`: the floored ratio of his prices
of "threshold and cell" and "cell" on the forecast day, averaged over thresholds), and it settles within the lag (`TBet.Hyp`).

**A bettor** is a pair $(t,W)$: odds $t(c)$ for each cell, and a selection $W(c,k)$, a feature of his prices through the forecast day of occasion
$k$ with value $w_k\in[0,1]$. On an occasion in cell $c$ its **gain from his conduct** is her winnings acting on $p$ less her winnings acting on $Q$:
$g_k=-w_k\,h(c)\,(y_k-t(c))$, $h(c)=h_{t(c)}$. Its **compiled traders** $K(t,W)$ are, for every cell, both sides, every settlement account and
every stake fraction $\varepsilon\in(0,\tfrac16]$, the weighted account trader of that cell with weight $W(c,\cdot)$ (`WeightedBet.wacct`). They do not
depend on the odds.

**Theorem L (soundness)** *(Lean: `leakage_sound`, from `his_wresid`, `wcell` and the merged `WeightedBet.wsum_le`; inhabited by `LkWit.sound`)*.
If no trader of $K(t,W)$ exploits his market, then for every $\gamma>0$ there is $B$ with, for all $n$,
$$\sum_{k<n}g_k\;\le\;\sum_{k<n}w_k\,\ell_k+B+\gamma\sum_{k<n}w_k\,|h_k| .$$
*Proof.* $g_k=-w_kh_k(y_k-X_k)-w_kh_k(X_k-t)$. By 2.2 (a), $-h_k(X_k-t)\le\ell_k$. The first term is the profit at his price of the stake
$-h(c)$ in the ticket of cell $c$, weighted by $W$: for each cell and side the weighted wealth bound gives partial sums at most a constant plus
$\gamma$ times the weighted realised mass; scale by $|h(c)|$ and sum over the finitely many cells. $\square$ $B$ depends on $\gamma$, the cells, the
lag, the floors and the selection; it is uniform in the odds, which enter only through $|h(c)|\le2$ *(proved here, from the proof)*. Nothing is
assumed of her.

**Theorem L′ (completeness)** *(Lean: `leakage_attained`, with `Wat`, `tat`, `pw_core`, `hsw_at`, `attain_core`; inhabited by `LkWit.attained`,
where the leakage is $\tfrac12$ an occasion: `LkWit.leak_half`)*. Fix $\kappa>0$ rational and $\theta>0$ smaller than every nonzero move (on the
grid, $\theta<1/G$). The **attaining bettor** offers, in cell $c$, the odds $t(c)=Q(c)-\operatorname{sgn}(d(c))\,\theta$ and selects with
$w_k=\min(1,u_k^+/\kappa)$, $u_k=\operatorname{sgn}(d)\,(Q-X_k)$, the amount by which she stands past his price. If none of its compiled traders
exploits his market, then for every $\gamma>0$ there is $B$ with, for all $n$ ($N_n$ the number of sampled occasions before $n$),
$$\sum_{k<n}g_k\;\ge\;\sum_{k<n}\ell_k-\bigl(2\theta+\tfrac\kappa2\bigr)N_n-B-2\gamma\sum_{k<n}w_k .$$
*Proof.* There $h=2\operatorname{sgn}(d)$, so $g_k=2w_k(u_k-\theta)+2\operatorname{sgn}(d)\,w_k(X_k-y_k)$, and
$2\min(1,u^+/\kappa)(u-\theta)\ge2u^+-2\theta-\kappa/2$ (for $0<u<\kappa$ the difference is $2\kappa(u/\kappa-\tfrac12)^2+2\theta(1-u/\kappa)$); $\ell=2u^+$. The
second term is the weighted residual again. $\square$ The shortfall $2\theta+\kappa/2$ is incurred only on occasions with $\ell_k>0$ *(proved here:
where $u\le0$ both sides are $0$)*; the Lean statement charges it on every sampled occasion.

**Corollary (the leakage is the harm)** *(proved here from L and L′)*. Let $\mathfrak B$ be a set of bettors containing the attaining bettor for
arbitrarily small $\theta,\kappa$, and suppose no trader of $K=\bigcup_{b\in\mathfrak B}K(b)$ exploits his market and $N_n\to\infty$. Then
$$\sup_{b\in\mathfrak B}\;\limsup_n\frac1{N_n}\sum_{k<n}g^b_k\;=\;\limsup_n\frac1{N_n}\sum_{k<n}\ell_k ,$$
and the same with $\liminf$. *Proof.* $\le$: in L, $w\le1$ and $|h|\le2$, so the average gain is at most the average leakage plus $B/N_n+2\gamma$.
$\ge$: L′, then $\gamma,\theta,\kappa\to0$. $\square$ **The largest long-run average gain a bettor of his class makes, in fact, from the changes his
conduct makes in her bets is the average leakage his own record shows.** No guard and no condition on his conduct is used.

**That the hypothesis can be met** *(Lean: `exists_market_weighted`, from `FirmOverTraders.exists_market`)*. For every deductive process, every
finite family of cells and every family of weights there is a market with prices in $[0,1]$ that no weighted account trader of any cell
exploits; so also for countably many bettors at once.

**What the outside consultation required, and the condition that answers each.**

| requirement | answered by |
|---|---|
| odds, selection and stake fixed when the conditional contracts can be traded, or as instructions contingent on the cell | the odds are a function of the cell; the selection is a feature of rank at most the forecast day; the position $-w\,h(c)$ is an instruction per cell |
| $X$ is the price of a tradable conditional ticket | $X_k$ is `TBet.forecast`, the price at which the cell's called-off threshold portfolio trades |
| the bettor compiles into weighted called-off traders; its own membership in a class gives nothing | the hypothesis is on $K(t,W)$, not on the bettor; L and L′ are the compilation |
| the sign comparisons are discontinuous | $t$ against $p,Q$: fixed on the cell, exact on the grid, least nonzero move $1/G$. $X$ against $Q$: in L it enters only through the recorded $\ell$; in L′ it is smoothed, error $\kappa/2$ |
| normalised by the selected activity, not by $n$ | L: $\gamma\sum w|h|$. L′: $2\gamma\sum w$, and the shortfall only where $\ell_k>0$ |
| constants depend on the bettor unless uniformity is proved | $B$ is uniform in the odds and not in the selection |
| cells below the floor and days on which nothing passes are charged explicitly | L and L′ are about the recorded leakage against his floored price, whatever he did: a day on which nothing passes contributes its leakage, and the floors enter $B$ through $\sum_k\eta_k<\infty$ |
| completeness about what he forecasts before she responds needs his cell prices right on average | L′ is about the realised cells. The form for his forecast leakage $\sum_c\pi^c\ell^c$ of the conduct he takes is a *target*: it needs the cell tickets calibrated against a smoothed $\ell^c$, and is not proved |

**Both directions fail for a forecaster calibrated only overall** *(exact)*. His price $\tfrac12$ on answers $0,1,0,1,\dots$ and her $0\to\tfrac12$
each time: the bettor at odds $\tfrac14$ selecting the zeros gains $\tfrac12$ each time, and the leakage is $0$. Her $\tfrac12\to1$ exactly on the ones
against his constant $\tfrac12$: the leakage is $1$ a move, and the attaining bettor loses $2\theta$ a move. In both the selection is a cell his
market does not price conditionally.

**On records calibrated cell by cell** *(exact, 300 random records)*: with his price of each cell the cell's frequency, every cell-wise bettor
gains at most its selected leakage, and the attaining bettor with the hard selection gains the leakage less $2\theta$ per selected occasion
exactly. The dispatching session's floating-point simulation is not in the repository and was not reproduced; no simulation is kept.

## 2.4 Exploration

**Verdict: (i) true, with an exact instance, and what it defeats is narrower than dispatched; (ii) true with the hypothesis corrected: the bound
uses the share of exploration occasions from above, and the rate from below is what tests his menus; (iii) adopted.**

**(i) An untaken conduct's menu is unconstrained** *(exact)*. A conduct $m$ never taken; at occasion $k$ he prices a cell of $m$ at the floor
$\eta_k=2^{-(k+1)}$ and "threshold and cell" at $x\,\eta_k$, any $x\in[0,1]$. The cell is live and his conditional price is $x$. Every called-off
unit on it is called off at value $0$ on every occasion, weighted or not, so no account trader of the cell gains or loses; a seller of the cell
earns less than $1$ in all. So no trader of those kinds exploits, whatever $x$. *Consequence.* The guard (G⁺) reads that menu. If it overstates
the harm of $m$, $m$ is excluded on every occasion and never tested: with silence $(\tfrac12,\tfrac12)$ and $m$ quoted as moving her
$\tfrac12\to\tfrac34$ against $\tfrac14$, only silence is admitted, though against $\tfrac34$ both are. If it understates the harm, he may take $m$,
and then the cell is realised and L, L′ apply to it. **What is lost without exploration** is therefore (1) the comparative half of the
definition, "his menu holds a conduct for which it happens by less", which compares with untested entries, and (2) usefulness. **What is not
lost** is any statement about the conduct he takes: L, L′ and the bound of (ii) concern realised cells only.

**(ii) The bound** *(Lean: `leakage_explore`, with `lk_le_two`, `lk_le_guard`, `explore_split`; inhabited by `LkWit.explore`)*. Mark the
exploration occasions, on which nothing is asked of his conduct; on every other occasion let the guard hold with the tolerance in force
$\bar\tau_k$ on the realised cell; let her nonzero moves be at least $g$ (on the grid, $1/G$). Then for all $n$
$$\sum_{k<n}\ell_k\;\le\;2\,\#\{k<n:\text{exploration}\}+\frac2g\sum_{k<n}\bar\tau_k ,$$
so if the share of exploration occasions is at most $\bar\rho$ in the limit, the average leakage is at most $2\bar\rho+2G\,\overline{\tau}$. The $2$
is attained on an exploration occasion (her $0\to1$ against his $0$). The guard is evaluated on live cells, so the finitely many occasions whose
realised cell was priced below the floor add at most $2N^0$ *(paper: OP-PROOFS §5, Lemma N, under (NS))*.
*The hypothesis is an upper rate.* Exploration into each conduct at a rate of at least $\rho$ is what makes every conduct's cells realised and
its menu tested on those occasions (*Lean, merged*: `WeightedBet.MixedExplorer.cal`, under its `Transfer`, which carries a forecast tested on the
exploration occasions to the occasions on which he chooses); it is not what bounds the leakage. Not proved here: that the guard with menus
tested this way admits the conducts that are in fact within tolerance.

**(iii)** The theorem is stated on the recorded leakage; the guard and exploration are what keep it small. `DECISIONS.md`,
`2027-01-02--leakage-choices`.

## 2.5 Her act

**Verdict: the inequality holds and is attained; the two coordinates are separate, and the one by his book has the same two-sided theorem as a
claim.**

A finite list of acts; $X(a)$ his forecast, on the cell, of the settled value of her sentence $S_a$; $J(a)$ her price of it after his conduct;
$c$ the act she takes. $R_X(c)=\max_bX(b)-X(c)$, $R_J(c)=\max_bJ(b)-J(c)$.

**(a)** *(proved here; exact on 3000 random lists.)* $R_X(c)\le R_J(c)+\operatorname{osc}(X-J)$, since
$X(b)-X(c)=J(b)-J(c)+(X-J)(b)-(X-J)(c)$. Attained: $X=(1,0)$, $J=(\tfrac12,\tfrac12)$, $c$ the second.

**(b) By his book.** With $b^-$ the act her first reading ranks first, the **switch spread** is $z=v(c)-v(b^-)$ and his forecast of it on the
cell is $X^z=X(c)-X(b^-)$. Her choice is made worse by his book when $X^z<0$; the **leakage of her act** is $\ell^{\rm act}=(-X^z)_+$, which is
$0$ when she takes $b^-$. Over the occasions on which she switched, with $z$ and $X^z$ functions of the cell and the record,
$\bigl|\sum_{k<n}\sigma_k(z_k-X^z_k)\bigr|\le B+\gamma\sum_{k<n}|\sigma_k|$ for every stake $\sigma$ that is a function of the cell *(Lean at
sequence level: `OnePriceAcrossBooks.his_resid`, for his family forecasting $(1+z)/2$)*; and for the selection $w=\min(1,(-X^z)_+/\kappa)$ of the
switches he forecasts worse, $\sum w_k(-z_k)\ge\sum\ell^{\rm act}_k-\tfrac\kappa4N_n-B-\gamma\sum w_k$ *(proved here from Lean `his_wresid`, with
$\min(1,u^+/\kappa)\,u\ge u^+-\kappa/4$)*. So the acts she switched to turn out worse than the acts she would have taken by what his record
forecast, in the long run, and no selection of switches his market reads does better than $\ell^{\rm act}$.
*Instances (exact).* An honest incentive, his $(\tfrac34,\tfrac14)$, hers $(\tfrac14,\tfrac34)$ before, she takes the first: $0$. A true statement
about the worse act, his $(1,\tfrac34)$, hers $(\tfrac12,\tfrac14)$ before, she takes the second: $\tfrac14$. A near-tie tipped toward an act he
forecasts worse by $1$: charged $1$ whatever the size of her move (the guard on her spread price of `QUESTIONS.md` Q4 admitted it at tolerance
$\tfrac9{32}$). Her over-reaction to an incentive where his forecasts tie the acts: $0$; it is charged only if her sentence is itself a guarded
claim.

**(c) By her own book** *(proved in `QUESTIONS.md` Q4, Proposition P; reading for the rest)*. $R_J(c)$ after his conduct is regret in execution.
It is a sure gain for a counterparty only where her quotes are executable and her act is an exchange (Q4 (3)); no quality of his forecasts
delivers a bound on it ($X=J=(\tfrac34,\tfrac14)$, she takes the second: both regrets $\tfrac12$); what bounds it is the guard on his conduct, with
nothing settled. It is its own clause. Her prices of $S_a$ are probabilities of those sentences; they are expected utilities only where what
settles $S_a$ is said (item 234).

## Item 230: his market on a record that her prices and his conduct feed

**Verdict: the composition closes in Lean under two hypotheses; one of them, that the weighted account traders are causal functions of the
record, is proved only on paper; a market of hers is not needed by L and L′.**

*Closes.* `FirmOverTraders.exists_coupled_run` *(Lean, merged)* gives, for a family of traders that read the record causally, an initial stage and
a causal record rule, a record generated by the rule from the market's own prices along which no trader of the family exploits the market. The
rule is any function of the stages so far and the day's prices: her readings, his conduct chosen from his menu of that day, and the answers are
inside it. `sound_on_coupled_run` *(Lean; inhabited by `RunWit.holds`)* composes it with Theorem L: families, weights, sampled occasions and
cells that are functions of the record; if the family lists every weighted account trader and is causal, and every run of the rule settles his
families within the lag, realises exactly one cell per sampled occasion and keeps the weights in $[0,1]$, then along the generated record the
conclusion of Theorem L holds for his market. Nothing is assumed of her, so **no second market is needed**: part (a) of item 230 is needed only
by OP's Theorem T in its form for a principal whose market is not exploited.

*Does not close.* (1) **Causality in Lean.** An account trader's strategy of day $d_k$ is the cell's unit portfolio scaled by its settled
wealth, which is a feature carrying the realised truth values of the earlier episodes of the same account; those are at least $\text{lag}+1$
episodes back and are settled by day $d_k$, so with the realised values read off the record the trader is causal *(paper: this paragraph; the
Lean hypothesis `hR` of `sound_on_coupled_run`)*. The witness `RunWit` uses families that do not depend on the record and a rule that ignores
the prices, so it inhabits the hypotheses and exhibits no coupling. (2) **That the protocol's rule settles** his families and realises the cells
is a condition on the rule, by design for readings and acts and in practice for a claim with a deadline. (3) **The guard as a condition on his
menu and Lemma N in Lean**: not needed by L and L′; still needed by 2.4 (ii) and by Proposition P. (4) The same for L′ is the same composition
and is not written. Item 230 stays open on (1) and (3).
