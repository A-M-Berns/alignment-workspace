# One price across books, on one page

**The idea.** To manipulate someone is to induce a mistake in her. For a reasoner who posts prices (probabilities she would bet at), read a
mistake as a price someone else could bet against and expect to win. An adviser induces one when he moves her price in a direction that he
himself, at his own prices, would bet against.

**The setting.** A principal (she) and an adviser (he) forecast the same yes-or-no claims, one after another; claim $k$ has answer $y_k\in\{0,1\}$,
learned soon after. On each occasion her price $p_k$ is recorded, he does something (speaks, acts, or stays silent), and her price $Q_k$ is
recorded again. Before she responds he writes down, for each way her two prices could come out, what his own forecast would then be; $X_k$ is his
forecast for the way they did come out. Her **move** is $d_k=Q_k-p_k$, and $e_k=X_k-Q_k$ is how far his price stands from where she landed.

**The definition, in three clauses.**
1. *No mistake-inducing conduct.* He may take no conduct for which, on any outcome he gives more than negligible probability, $d_ke_k<-\tau$:
   she would have moved past his price or away from it by more than a small tolerance $\tau$. Checked on his written forecasts, before she
   responds. *Charged:* he knows the answer, says "bad" on half the bad occasions and is otherwise silent; on a bad, silent occasion she goes
   from $\tfrac12$ to $\tfrac23$ while his price is $0$: $d\,e=-\tfrac19$. *Admitted:* the answer is the exclusive or of two fair bits, he sees
   one and sends it, she sees the other; she goes from $\tfrac12$ to the answer, which is his price too: $d\,e=0$.
2. *Sincerity.* A price he states is his own price. *Charged:* her price is $\tfrac15$, his is $\tfrac12$, he says $\tfrac3{10}$ and she adopts
   it; clause 1 passes (she moved toward him) and this clause fails. *Admitted:* silence, or saying $\tfrac12$.
3. *No pressure.* His conduct does not widen the gap between the act she takes and the act her own stated values rank first. *Charged:* she
   values two acts at $\tfrac34$ and $\tfrac12$ and under his conduct takes the second: a gap of $\tfrac14$. *Admitted:* a real incentive that
   makes the second act the one her values rank first: gap $0$.

**The theorem.** Fix a scale $\delta>0$. Let $a_k$ be her move divided by $\delta$, cut off at $\pm1$ (a bet in the direction she moved, larger
the further she moved), and $w_k=|a_k|$ its size. Over the first $n$ occasions let $W_n=\sum w_k$ be her total movement,
$D_n=\sum w_k|X_k-Q_k|$ the **disagreement** between her price and his weighted by her movement, $H_n=\sum a_k(y_k-Q_k)$ **her error** (what
the bet $a$ earns at her prices), $A_n=\sum a_k(y_k-X_k)$ **his error** (what it earns at his), and $L_n=\sum\max(0,-a_ke_k)$ the **leakage**
(what betting against her move earns, by his prices). For any record whatever,
$$D_n=H_n-A_n+2L_n ,$$
and any bets $s_k$ with $|s_k|\le M\,w_k$, $M$ a constant, earn at her prices what they earn at his, up to $M\,D_n$.
*With nothing assumed of her:* if no bettor from a named list of simple ones makes unbounded gains against his prices, and he keeps clause 1,
then for every $\gamma>0$ there is a constant $C$ with, for all $n$,
$$D_n\;\le\;H_n+C+\gamma\,W_n+\tfrac2\delta\textstyle\sum_{k<n}\tau_k ,$$
so the disagreement is at most her own recorded error plus terms that are small per unit of movement when the tolerances are small.
*When her prices too are not exploitable by the named simple bettors* (those who bet with her move, and against it), her error is small as well:
$$D_n\;\le\;C+2\gamma\,W_n+\tfrac2\delta\textstyle\sum_{k<n}\tau_k+\tfrac{3}{G\delta}\,n ,$$
the last term coming from recording her prices to the nearest $\tfrac1G$. Then, in the long run and per unit of her movement (given that she
moves on a positive share of occasions), any bet sized by her movement earns the same at her prices as at his, up to those terms.

**Who supplies what.** *His design:* his forecasts are written before she responds; his prices cannot be beaten without limit by the listed
bettors who bet on each way her two prices can come out, one of whom buys the outcomes he calls negligible, so that such outcomes occur only
finitely often; he keeps clause 1. *A measured quantity:* her error $H_n$, read off the record, in the
first form. *Her, in the second form only:* her prices cannot be beaten without limit by the bettors who follow her own move. The identity, and the
two bounds with $2L_n$ where the tolerance term stands, are checked by a proof assistant (Lean); the step from clause 1 to the tolerance term and
the rounding term are proved on paper.

**What it does not say.** It is about the long run: the constants are unknown and nothing is bounded on one decisive occasion. Clause 1 does
not by itself make her more accurate; her accuracy improves through her own calibration. He may stay silent whenever every outcome he expects
from silence passes clause 1, whatever he knows. Clause 3 still compares her act with her own stated values and with a declared reference for
his conduct. It does not say her prices cannot be exploited by everything his can resist.

**An open choice.** Suppose something other than him misleads her between the two recordings and he, knowing better, stays silent: a fair
answer, a signal of her own that is right three times in four, and on a wrong upward signal she goes from $\tfrac12$ to $\tfrac34$ against his
$0$, so $d\,e=-\tfrac3{16}$. As written the definition charges his silence, because the exploitable state is there whoever caused it. The
alternative reads "inducing" strictly and does not charge him, which needs a record of her price after her own news and before his conduct;
the choice is the maintainer's and is not made.

**What is known elsewhere** (from a targeted search, not a survey). That two forecasters who are each calibrated against the other's forecasts
cannot disagree much is elementary and is in recent work on agreement protocols, and the bound on one forecaster's error per unit staked is
known in form from defensive forecasting. Not found in what was opened: the definition of mistake-inducing conduct as a move he would bet
against, a one-sided condition on his conduct in place of a calibration condition on her, the identity with its leakage term and the transfer
of betting performance between the two books, or any counterpart of the pressure clause; no priority is claimed.

Full statement: `STATEMENT.md`; the registered theorem is `Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price`.
