# Proofs for the statement of this round

**Standing.** Proofs of every statement of `STATEMENT.md` marked *proved here*, and the matching of its small market to the hypotheses of the Lean
declarations its Theorem T cites. "The file" is `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`; **WB** is `WeightedBet.lean` and **COL**
`CalledOffLearner.lean` beside it; **MEMB** is `../2026-12-07-existence/MEMBERSHIP.md`; **EXIST** is `EXISTENCE.md` of
`../2026-12-05-two-inductor-representation/`. Notation is the statement's. An outside correctness review has read this file and the statement, not the Lean. Provenance `ci-only`.

## 1. Proposition C (the deterministic core)

*(Lean: `abs_mul_abs_eq`, `core_identity`, `transfer_le`, `leak_scale`, `leak_stake_le`.)* For reals $a,e$: $|a||e|=|ae|$, which is $ae$ if $ae\ge0$ and
$ae+2(-ae)$ otherwise; so $|a||e|=ae+2(-ae)_+$. With $e_k=X_k-\hat Q_k$, $a_ke_k=a_k(y_k-\hat Q_k)-a_k(y_k-X_k)$; summing gives $D_n=H_n-A_n+2L_n$.
For stakes with $|s_k|\le M|a_k|$: $s_k(y_k-\hat Q_k)-s_k(y_k-X_k)=s_ke_k$ and $|s_ke_k|\le M|a_k||e_k|$; sum. For the stake $a=\max(-1,\min(1,d/\delta))$:
if $d\ge0$ then $0\le a\le d/\delta$, so for $e\ge0$ the leakage $(-ae)_+$ is $0$ and for $e<0$ it is $a(-e)\le\delta^{-1}d(-e)=\delta^{-1}(-de)_+$; the
case $d\le0$ is the same with $(a,d,e)$ replaced by $(-a,-d,-e)$, which changes no product. $\square$

## 2. Proposition St (the static form)

One probability space; $y\in\{0,1\}$; $\mathcal F$ her information after his conduct, $\mathcal G$ his information. $Q=\mathbb E[y\mid\mathcal F]$; $p^-$
is $\mathcal F$-measurable (a number she held before and still knows); $d=Q-p^-$; $X=\mathbb E[y\mid\mathcal G\vee\sigma(p^-,Q)]$.
*Proof.* $d$ is bounded and $\mathcal F$-measurable, so $\mathbb E[d(y-Q)]=\mathbb E[d\,\mathbb E[y-Q\mid\mathcal F]]=0$. $d$ is measurable for
$\sigma(p^-,Q)$, a sub-field of the one $X$ conditions on, so $\mathbb E[d(y-X)]=0$. Subtracting, $\mathbb E[d(X-Q)]=0$. A non-negative variable of mean
zero vanishes almost surely. For the loss: $(y-p^-)^2=(y-Q)^2+2d(y-Q)+d^2$, and the middle term has mean zero by the first identity; the guard was not
used. $\square$ Nothing is asked of $p^-$ but that she still knows it: it need not be a conditional expectation, and `run.py` draws it both ways. $X$
conditions on her two prices because the menu of §1 does; with $X=\mathbb E[y\mid\mathcal G]$ alone the second identity fails (the exclusive-or instance:
his price before her response is $\tfrac12$, and $d(y-X)=\tfrac14$ on every occasion).

## 3. Her side: the matching, and the mismatch

**The objects.** Her market is a `History` $P$ and the record a `DeductiveProcess`. Two families of COL's type `TBet`, on the same sentences:

| field | the after-family `T` | the before-family `Tb` |
|---|---|---|
| forecast day `d k` | the day of step 5 of occasion $k$ | the day of step 2; `Tb.d k ≤ T.d k` (`hd`) |
| `mesh k` | $1$ | $1$ |
| condition `ψ k` | the sentence "occasion $k$ is held" | the same |
| threshold `φ k 0` | the sentence "the answer at $k$ is yes" | the same |
| floor `η k` | $\eta_k$ | $\eta_k$ |
| `r k`, `y k 0` | whether the occasion is held; whether $y_k=1$ | the same |
| `lag` | the settlement lag, in occasions | the same |

With one threshold `T.Ym k` is $y_k$ and `T.forecast P k` is $\min\bigl(1,\;P_{d_k}(\text{yes}\wedge\text{held})/\max(P_{d_k}(\text{held}),\eta_k)\bigr)$.
**That number is what form (ii) calls her after-price $Q_k$**, and `Tb.forecast P k` her before-price $p^-_k$: the floored conditional price of the
claim on the day of the reading. `T.Hyp P DP` asks: $\sum\eta_k<\infty$; the prices used are non-negative; every world consistent with the stage of day
`d (k + lag + 1)` gives "held" and "yes and held" their realised values, which is (Set) and (Rec); every stage has a consistent world.

**The weights** *(Lean: `Wp`, `Wm`, `rank_Wp`, `rank_Wm`, `den_Wp`, `den_Wm`, `Wp_mem`, `Wm_mem`)*.
`Wp k = eMin (const 1) (mul (const δ⁻¹) (max (const 0) (eSub (eForecast T k) (eForecast Tb k))))` and `Wm k` with the two forecasts exchanged. Each is a
feature of the prices of days `Tb.d k` and `T.d k`, of rank at most `T.d k`, with value $\min(1,(Q_k-p^-_k)_+/\delta)$, respectively
$\min(1,(p^-_k-Q_k)_+/\delta)$, in $[0,1]$ for $\delta>0$. Their difference is her **exact stake** `aex`, $d/\delta$ cut to $[-1,1]$ at her exact
prices, and their sum its absolute value (`aex_eq`, `abs_aex`).

**The traders.** For each of the two weights, each side `up`, each account $j\le$ `lag` and each rational $\varepsilon\in(0,\tfrac16]$:
`(wacct (T.acct up j) W).trader ε` of WB. (NE-P) is `WNoExploit T W _ P DP up` for the four pairs (weight, side).

**The bound** *(Lean: `wside`, `her_resid`)*. For one weight and one side, `WB.wsum_le` gives for each such $\varepsilon$ a constant with
$\varepsilon\sum_{k<n}W_k\,z_k\le C+4\varepsilon^2\sum_{k<n}W_k\iota_k$, $z_k$ the signed error $\pm\iota_k(y_k-Q_k)$ and $\iota_k$ the indicator of a
held occasion; `WB.SubLin.of_eps` turns the family over $\varepsilon$ into: for every $\gamma>0$ a constant $B$ with
$\sum_{k<n}W_kz_k\le B+\gamma\sum_{k<n}W_k\iota_k$. Adding the upper side for $W^+$ and the lower side for $W^-$, and the other two:
$$\Bigl|\sum_{k<n}\iota_k\,a^{\rm ex}_k(y_k-Q_k)\Bigr|\le B_\gamma+\gamma\sum_{k<n}\iota_k|a^{\rm ex}_k| .$$
No hypothesis that the mass diverges, and none on the mesh. `WB.subLin_up` and `subLin_down` are not used: they are stated for a quantity read through
thresholds (`Reads`), and `subLin_down` asks that the mesh tend to infinity, which a one-threshold family does not meet; with the settled quantity taken
as `T.Ym` neither is needed.

**The mismatch.** The record holds $\hat p_k=\rho(p^-_k)$, $\hat Q_k=\rho(Q_k)$, and $0\le\rho(p)-p<\tfrac1G$; so $|d_k-(Q_k-p^-_k)|<\tfrac1G$. The
stake is $1/\delta$-Lipschitz in the update, so $|a_k-a^{\rm ex}_k|\le\tfrac1{G\delta}$ and $|w_k-|a^{\rm ex}_k||\le\tfrac1{G\delta}$. The file's
`mis` at occasion $k$ is $|a_k-a^{\rm ex}_k|+|\hat Q_k-Q_k|\le\tfrac1{G\delta}+\tfrac1G\le\tfrac2{G\delta}$ for $\delta\le1$. In `one_price` it enters
through $a_k(y_k-\hat Q_k)-a^{\rm ex}_k(y_k-Q_k)=(a_k-a^{\rm ex}_k)(y_k-\hat Q_k)+a^{\rm ex}_k(Q_k-\hat Q_k)$, whose absolute value is at most `mis`
because $y_k,\hat Q_k\in[0,1]$ and $|a^{\rm ex}_k|\le1$.

## 4. His side: the matching, and the guard

**The objects.** His market is a `History` $P_A$ on the record. He has a finite menu of conducts. The file's cell type `A` is the set of pairs
(cell of the grid, conduct); `cell k` is the pair that occurs at $k$; `st` is the stake of §1 of the statement, a function of the grid cell alone. For
each pair $c$ a family `Tm c`: forecast day the day of step 3; mesh $1$; condition "at $k$ her two readings are the cell's and his conduct is the
pair's", a conjunction of the record's threshold atoms of her two posted numbers and of the atom of his conduct; threshold the claim's sentence; floor
$\eta_k$; the lag. `hr`: the condition of `Tm c` is realised exactly on the held occasions whose pair is $c$. `(Tm c).forecast P_A k` is $X^c_k$, and
$X_k$ is that of the pair that occurs. `hy`: on a held occasion `(Tm (cell k)).Ym k` is $y_k$. `(Tm c).Hyp` is as in §3.

**The traders.** For each pair, side, account and $\varepsilon$: `((Tm c).acct up j).trader ε` of COL, unweighted. (NE-A) is `hne`.

**The bound** *(Lean: `cell_side`, `cell_pm`, `sum_cells`, `subLin_sum`, `his_resid`)*. For one pair and one side `COL.TBet.Hyp.sum_le` with
`WB.SubLin.of_eps` gives, for every $\gamma$, $\pm\sum_{k<n}\iota^c_k(y_k-X^c_k)\le B_c+\gamma N^c_n$, with $\iota^c$ the indicator and $N^c_n$ the
count of the pair's occasions. For the upper bound on $A_n$ multiply by $|{\rm st}(c)|$, taking for each pair the side given by the sign of ${\rm st}(c)$ (the upper side where
the stake is positive, the lower where it is negative), and sum over the pairs; **the bound on $-A_n$ reverses the choice of side at every pair**, which
is why (NE-A) asks both sides of each. Since
$A_n=\sum_c{\rm st}(c)\sum_{k<n}\iota^c_k(y_k-X^c_k)$ and $\sum_c|{\rm st}(c)|N^c_n=W_n$,
$$|A_n|\le\sum_c|{\rm st}(c)|B_c+\gamma\,W_n .$$
The masses add to $W_n$, so $\gamma$ is not divided among the pairs, and a pair that occurs finitely often costs a constant. `COL.menu_unbiased` and
`CalledOffBet.Bet.unbiased` are not used: each concludes that a sample average has limit superior at most zero, under the hypothesis that the sample's
count diverges, and carries no exposure weight.

**The guard and the leakage.** At an occasion whose pair was live and whose conduct passed the guard,
$(-d_k e_k)_+=(-d_c(X^c_k-q_j))_+\le\tau_k$, so by §1 $(-a_ke_k)_+\le\tau_k/\delta$. At any occasion $(-a_ke_k)_+\le|a_k||e_k|\le1$. Hence
$L_n\le\delta^{-1}\sum_{k<n}\tau_k+N^0_n$, with $N^0_n$ the number of occasions before $n$ whose pair was not live.

## 5. Lemma N (surprises)

**The cheap-cell buyer** of a pair $c$: on the day of step 3 of each occasion it buys $\sigma_k=(1-\pi^c_k/(2\eta_k))_+$ units of the pair's condition
sentence at its price $\pi^c_k$, and does nothing else. $\sigma_k$ is a feature of that day's price (`max`, `const`, `mul`, `price`). (NS): none of these
traders, one per pair, exploits his market.

*Proof of the lemma* *(on paper, against the library's `Trader.Exploits` as read: the plausible net worths are bounded below and not bounded above)*.
$\sigma_k>0$ only if $\pi^c_k<2\eta_k$, so the cost $\sigma_k\pi^c_k$ is at most $2\eta_k$, and in any world the trade of occasion $k$ is worth at least
$-2\eta_k$: the net worth is at least $-2\sum_k\eta_k$ in every world on every day. At an occasion where the pair occurs while not live,
$\pi^c_k<\eta_k$, so $\sigma_k>\tfrac12$, and once the condition has settled every consistent world gives the trade the worth
$\sigma_k(1-\pi^c_k)\ge\tfrac12(1-\eta_k)$. If such occasions were infinitely many, then, $\eta_k\to0$, the net worth on a consistent world would exceed
any bound at a late enough day: the trader would exploit his market. So each pair is a surprise finitely often, and there are finitely many pairs.
$\square$ `run.py` checks the three inequalities on random prices.

## 6. Proposition M (membership of the witness traders)

The classes are MEMB §2.0's: **(L)**, the trader is the realisation of one member of a countable causal family (its day-$n$ strategy a function of the
stages through day $n$); **(C)**, it is the realised trader of one clocked record-query machine of EXIST's (D2).

**Proposition M.** Fix the grid, the scale $\delta$ (rational), the finite menu of conducts and the lag, and let the fixed data of the families of
§§3 and 4 meet EXIST's (R1) to (R3), with the record admissible for them in the sense of its (R4).
**(a)** Each weighted trader of §3 is in (L), and in (C).
**(b)** Each cell trader of §4 is in (L), and in (C).
**(c)** Each cheap-cell buyer of §5 is in (L), and in (C) if $\eta_k$ is computed in time polynomial in the day with numerator and denominator of
polynomially many digits.

*Proof.* (a) MEMB Proposition 4W, whose template is `(wacct (T.acct up j) W hW).trader ε` for a weight written by a rule from $k$, declared constants
and the stage of the forecast day. Here the rule reads nothing from the record: `Wp k` and `Wm k` are written from $k$ and $\delta$ alone, as
expressions in the day's prices and those of the earlier day `Tb.d k`, a price feature of an earlier day being in the grammar (MEMB §2.2, last row).
This is the case of that note's clamp-weighted row: member under the representation conditions of the unweighted family and nothing else. Size, by
MEMB's count of `eForecast` ($17M+3$ nodes at mesh $M$, here $M=1$): `eSub` adds $3$ nodes, `max` with a constant $2$, `mul` by a constant $2$, `eMin`
with a constant $8$; so a weight has at most $2(17M+3)+15=34M+21$ nodes (counted by hand; only that it is a polynomial is used), and the bound of Proposition 4W is one.
(b) EXIST Proposition 4 as stated, for the fixed data of `Tm c`. Its condition is a conjunction of record atoms (thresholds of her two posted numbers,
the conduct) that are named before the forecast day and whose truth is generated after his prices of that day and enters a later stage, by the
settlement deadline: the case of MEMB §2.2's row for families conditioned on a communication class.
(c) The strategy of day $n$ is one trade, written from $k$ and $\eta_k$, on a sentence computed from $k$; it reads no stage. A constant family is
causal. $\square$

**What it does not cover.** (i) Anything in Lean: no declaration defines a test trader as a function of the process (MEMB §6.2). (ii) A grid, scale or
menu that changes with the occasion. (iii) **His market and hers generated together on one record.** MEMB's Theorem E2 (d) couples one market with a
record its prices feed; here her readings feed his conditions and his conduct feeds her prices, and the coupled pair needs the paired generation scheme
that note leaves out. What the file proves is weaker and unconditional: for any one record, a market for her that none of her witness traders exploits
(`exists_her_market`, from `FirmOverTraders.exists_market` over the countable family, enumerated through `exists_surjective_nat`), and the same lemma
gives one for him over his list. (iv) Efficient computability of any trader beyond the clock bounds cited.

## 7. Theorem T

**(i).** `one_price_any_principal`, with the objects of §4, `Qh` $=\hat Q$ and `y` the answers: for every $\gamma>0$ there is $C$ with, for all $n$,
$D_n-H_n-2L_n\le C+\gamma W_n$. It is `his_resid`'s lower side and the identity of §1 at each occasion. The bound on $L_n$ is §4's with Lemma N. The
sentence on strategies is Proposition C. $D_n\ge0$ and $A_n\ge-(C+\gamma W_n)$ give $H_n=D_n+A_n-2L_n\ge-(C+\gamma W_n+2L_n)$. With $W_n\le n$ and $L_n\le\delta^{-1}\sum_{k<n}\tau_k+N^0$:
$\liminf_nH_n/n\ge-\gamma-2\bar\tau/\delta$ for every $\gamma$. And $H_n-D_n=A_n-2L_n$ with $|A_n|\le C+\gamma W_n$: if $W_n\to\infty$ and $L_n=o(W_n)$,
$(H_n-D_n)/W_n\to0$. The guard at a positive tolerance does not exclude an overshoot at every occasion: $p^-=0$, $Q=1$, $X=y=0$, $\delta=\tau=1$ gives
$-d\,e=1\le\tau$, stake $1$ and $H_n=-n$; there $A_n=0$, $D_n=L_n=n$.

**(ii).** `one_price`, with the objects of §§3 and 4: for every $\gamma>0$ there is $C$ with
$D_n-2L_n-\sum_{k<n}{\rm mis}_k\le C+\gamma\bigl(W_n+\sum_{k<n}|a^{\rm ex}_k|\bigr)$. By §3, $\sum_{k<n}{\rm mis}_k\le n(\tfrac1{G\delta}+\tfrac1G)$ and
$\sum_{k<n}|a^{\rm ex}_k|\le W_n+\tfrac n{G\delta}$; for $\gamma\le1$ and $\delta\le1$ the terms in $n$ add to at most $\tfrac{3n}{G\delta}$.

**Normalisations.** $W_n\le n$ and $N^0$ is finite. *Per occasion:* divide by $n$, let $n\to\infty$, then $\gamma\to0$. *Per unit of exposure:* divide by
$W_n\to\infty$; the constants vanish and $\gamma$ is arbitrary. *Per moved occasion:* on an occasion moved by at least $\delta$, $w_k=1$, so the sum of
$|e_k|$ over those before $n$ is at most $D_n$; divide by $K_n\ge\kappa n$; $\gamma W_n/K_n\le\gamma/\kappa$ and $\gamma$ is arbitrary.

**What transfers.** `transfer_subLin` with $\mu=w$ (and the exact exposure added, in form (ii)), $t_k$ the leakage plus half the mismatch: a strategy
with $|s_k|\le Mw_k$ and $\sum_{k<n}s_k(y_k-X_k)\le B_\gamma+\gamma W_n$ for every $\gamma$ has
$\sum_{k<n}s_k(y_k-\hat Q_k)\le B'_\gamma+\gamma\,(\text{the mass})+2M\sum_{k<n}t_k$; in form (i), directly from Proposition C and (i), the added
term is $M(H_n+2L_n)$. The bound on the profit at his prices is a hypothesis. Non-exploitation of his market by the strategy's trader (its plausible
net worth not both bounded below and unbounded above) does not give it: the profit path $+1,-1,-1,+1,+1,+1,+1,\dots$, in blocks of lengths $2^j$ with
sign $(-1)^j$, stands at $(1-(-2)^{j+1})/3$ after block $j$ and at exposure $2^{j+1}-1$; it is unbounded below, and after every even block it exceeds
a third of the exposure. Nor is $\sum_kw_k|e_k|<\infty$ needed for her book to be unexploited: with $y_k=\hat Q_k=1$, $\hat p_k=0$, $X_k=\tfrac12$ every
stake earns $0$ at her prices and $D_n=\tfrac n2$ (his market is then exploited; the instance is of the implication only).

**The policy of the statement's §6.** His price of each cell under his conduct is $\tfrac12$ (her bit is fair and independent of his), so the cell is
live and his forecast is $\tfrac34$ or $\tfrac14$ when $\eta_k\le\tfrac12$; at a floor $1$ the floored forecast of the upper cell is
$\tfrac12\cdot\tfrac34/1=\tfrac38$. The noise is drawn afresh and independently on each occasion. On every occasion $X_k=\hat Q_k$, so $D_n=L_n=0$ and $H_n=A_n=\sum a_k(y_k-Q_k)$ with $a_k=\pm1$ a function of
the two bits and $\mathbb E[y_k-Q_k\mid\text{the bits}]=0$: independent, bounded, mean zero; $H_n/n\to0$ almost surely (*classical*, the strong law).
