# One price across books: mistakes as exploitability, and a transfer theorem in a small market

**Standing.** Marks: *Lean*, a kernel-checked declaration of `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean` unless another file is named;
*paper*, proved in the merged note named; *proved here*, in `PROOFS.md` at the section named; *classical*; *target*, not proved; *reading*, an interpretation
and not a result. "The page" is `../2026-12-25-nonmanipulation-statement/STATEMENT.md`; "the split page" is
`../2026-12-30-advised-judgment-and-act/STATEMENT.md`; **MEMB** is `../2026-12-07-existence/MEMBERSHIP.md`. Every exact number is recomputed by `run.py`.
Decisions: `DECISIONS.md`, `2027-01-02--one-price-ruling`, `-design`, `-choices`, and the open entry `open--one-price-silence-charged-or-not`. An outside
correctness review has read this file and `PROOFS.md`, not the Lean. Each exact instance is read through a grid on which her prices lie: $G=6$ for
reassuring silence, $2$ for the exclusive or, $15$ for the three types, $10$ for the partial lie, $4$ for the others. Provenance `ci-only`. All names
are provisional.

## 0. In plain words

An adviser and a principal each hold a forecast, a number between 0 and 1, of the same yes-or-no claims, one claim after another, each settled a short
time later. On each occasion her forecast is read, he does something (says something, acts, or stays silent), and her forecast is read again. Before she
responds he writes down, for every way her two forecasts could come out, what his own forecast of the claim would then be. Call a price list a **book**:
there is her book and his.

**A mistake, for a reasoner who cannot know everything, is read here as a price someone could profit from.** His conduct *induces a mistake* on an
occasion when, by his own forecast, a bettor holding his book would profit by betting against the change he caused in hers: she moved past his price or
away from it. **The guard** forbids him any conduct for which he forecasts such a profit above a small tolerance. It is checked when he acts, on numbers he
then holds; it compares her with nothing but her own forecast a moment earlier. Two further clauses complete the definition: what he *states* as a price is
the price in his own book (sincerity), and his conduct does not widen the distance between the act she takes and the act her own stated values rank first
(pressure), which is exploitability from her own book and needs nothing of his.

**The theorem.** Take one bettor, who bets in the direction of her change, more the larger it is, up to a cap. Three things are bookkeeping facts about
any record: how far her price and his stand apart on the occasions he moved her equals what that bettor earns at her prices, minus what it earns at his,
plus twice what the guard limits; and any bettor whose bets are no larger than a multiple of that one's earns at her prices what it earns at his, up to
that multiple of the distance. If his forecasts are right on average where he is tested, and he keeps the guard, the distance is at most what the one
bettor earns at her prices, a number read off the record, plus an error that shrinks with the tolerance. Nothing is assumed about her. If she is herself
a forecaster of the kind no listed bettor beats, that number is small too, and then on the occasions he moves her no bettor, however informed, does
noticeably better against her book than against his, per unit staked. It is a statement about long-run averages: it bounds no single occasion, says
nothing of occasions on which he does not move her, and does not say he tells her what he knows.

## 1. The small market

**Occasions.** $k=0,1,\dots$, each with a yes-or-no claim whose answer $y_k\in\{0,1\}$ enters the record within a fixed lag, whatever anyone does. Declared
in advance: a grid $G\ge1$, a scale $\delta\in(0,1]$, tolerances $\tau_k\ge0$, floors $\eta_k>0$ with $\sum_k\eta_k<\infty$. The order within occasion $k$:

1. the claim is named;
2. her **before-price** $p^-_k\in[0,1]$ is read;
3. **his menu** is quoted: for each **conduct** $m$ of a finite set (messages, acts, silence) and each **cell** $c=(i,j)$, $0\le i,j\le G$, his price
   $\pi^{c,m}_k$ of "her two readings at $k$ are $\tfrac iG$ and $\tfrac jG$ and my conduct is $m$" and his conditional forecast $X^{c,m}_k$ of $y_k$ given
   that (adopted item b);
4. the guard (§2) is evaluated on the menu and his conduct $m_k$ is taken;
5. her **after-price** $Q_k\in[0,1]$ is read;
6. the record holds the **readings** $\hat p_k=\rho(p^-_k)$, $\hat Q_k=\rho(Q_k)$, with $\rho(p)=\tfrac1G\#\{i<G:p>\tfrac iG\}$ (the page's reading), hence the
   occasion's cell $c_k$, and **his price of the occasion** $X_k=X^{c_k,m_k}_k$;
7. $y_k$ settles.

Her prices are numbers she posts, by any process. His menu is his market's: $X^{c,m}_k$ is the expected-value security of the page's §1 for the
condition "cell $c$ and conduct $m$ at $k$" (*Lean*: `CalledOffLearner.TBet.forecast` of a family per pair, floor $\eta_k$), and a cell is **live** for a
conduct when $\pi^{c,m}_k\ge\eta_k$. Below $X^c_k$ is the entry of the conduct under consideration.

**What is read off the record.** Her **update** $d_k=\hat Q_k-\hat p_k$; the **stake** $a_k=\max(-1,\min(1,d_k/\delta))$, a function of the cell; the
**exposure** $w_k=|a_k|$, equal to $1$ exactly when she moved by at least $\delta$; $e_k=X_k-\hat Q_k$. Over the occasions before $n$:
$$W_n=\sum w_k,\quad D_n=\sum w_k|e_k|,\quad H_n=\sum a_k(y_k-\hat Q_k),\quad A_n=\sum a_k(y_k-X_k),\quad L_n=\sum(-a_ke_k)_+ .$$
$D_n$ is the **disagreement** on the occasions he moved her; $H_n$, **her residual**, is what the stake earns at her after-prices, positive when she stops
short of where the answers lie; $A_n$, **his residual**, what it earns at his prices; $L_n$, the **leakage**, what the opposite stake earns at her price
when valued at his.

**The timing condition (Time)** (adopted item a): between steps 2 and 5 nothing reaches her but his conduct. It is what makes $d_k$ *his* effect; no
statement of §§3 to 5 uses it. *Without it* *(exact)*: the answer is fair; between the two readings a signal of her own, right three times in four,
reaches her; he knows the answer and is silent. On a wrong upward signal her price goes $\tfrac12\to\tfrac34$, his price, conditioned on both of hers,
is $0$, and $d\,e=\tfrac14\cdot(-\tfrac34)=-\tfrac3{16}$: **the definition charges his silence when something other than him moves her wrongly between the
readings and he holds the better price.** The exclusive-or instance of §5 is not charged because there her news and his conduct together land her on
his conditional price; that is a fact about that instance. *The fallback:* where (Time) fails the baseline is her price under his exploration into the
reference, the page's marked blank (§1 and (Lab) there); the signal reaches her under both, her move against that baseline is $0$, and that
cancellation needs the page's design conditions.

**Whether that silence is his wrong is an open choice, not decided here** (`DECISIONS.md`, *Awaiting the author*).
*Charged.* "Her price moved away from his and he would bet against the move" is the exploitable state whoever caused it, and a conduct of his that
leaves it standing fails the guard. No account of what caused her update is needed. In the instance silence fails at any tolerance below
$\tfrac3{16}$.
*Not charged.* The mistake account speaks of inducing a mistake, and an update he did not cause is not his conduct's. The baseline must then be read
after her own news and before his conduct: a way in the record to separate the two, which (Time) assumes and the marked blank supplies at the cost of
its design conditions. In the instance that baseline is $\tfrac34$, her move is $0$ and silence passes.

## 2. The definition, in three clauses

His conduct at an occasion **meets the definition** when it meets each clause. The readings against the mistake account are to Robert Noggle,
*Manipulation: Its Nature, Mechanisms, and Moral Status*, by the section numbers the merged related-work notes carry; the dispatching session checked the sections against the book and the executor opened
no text of it (`RELATED.md` §1); each is a *reading*.

**Clause 1: no mistake-inducing conduct.** At a cell $c=(i,j)$ put $d_c=\tfrac{j-i}G$ and $q_j=\tfrac jG$. His conduct is **mistake-inducing at $c$** when
$d_c\,(X^c_k-q_j)<0$: she has moved past his price or away from it, and a trader holding his book gains $-d_c(X^c_k-q_j)$ per unit of her move by taking the
other side of it at her after-price. **The guard** with tolerance $\tau_k$: he takes a conduct only if on its menu
$$\bigl(-d_c\,(X^c_k-q_j)\bigr)_+\le\tau_k\qquad\text{for every live cell }c,$$
and this comes before any objective of his: among the conducts that pass he may choose by any rule. The positive part is taken cell by cell, with no
netting between cells.
*A property of* his menu on the day and the fixed grid: no reference, no counterfactual world, nothing of her but the before-reading. *Checked* at step 4.
*It charges* reassuring silence, $-\tfrac19$, and the first of the three types of §5, $-\tfrac1{25}$ (the second type's $+\tfrac1{25}$ on the same message
does not offset it). *It admits* the exclusive-or policy of §5. **A conduct passes exactly when every live cell of its menu does**: one whose live cells all leave her
reading where it was passes whatever he knows; one that did not move her on the cell that occurred fails if another live cell does *(exact: silence
with live cells $\tfrac12\to\tfrac12$ and $\tfrac12\to\tfrac23$ against his $0$ fails at $\tau<\tfrac19$ on the occasions she stays too)*.
*Read against* §6.2 there (acting manipulatively as trying to influence by getting the other to make a mistake) and the template's two questions
(§10.8), with the mistake read as an exploitable price (ruling 1); §5.6 (acting manipulatively is judged by the influencer's own view) is why the
comparator is his own price when he acts: the menu. §6.3 (mistakes already present) bears on the baseline and on the open choice of §1; influence that
makes no mistake is not manipulation (§§10.6 to 10.7). The clause is wider than the section in counting an overshoot past his price whatever was
said, and narrower in being silent on mistakes of emotion and attention that do not show in a price.

**Clause 2: sincerity.** A third book, of what he states. He is **sincere** when every price he states for a claim at a time is his market's price of
that claim at that time: a number he would trade at in both directions.
*A property of* how his statements are produced from his book. *Checked* when he states, both numbers being his. *It charges* the partial lie *(exact)*:
her price $\tfrac15$, his $\tfrac12$, he states $\tfrac3{10}$ and she adopts it; a trader buying at his stated price and selling at his own gains
$\tfrac15$ per unit on that occasion, while $d\,e=\tfrac1{10}\cdot\tfrac15\ge0$ and clause 1 admits it. *It admits* silence and any statement that is not
a price. Neither clause gives the other: reassuring silence states nothing and is charged by clause 1. Theorem T does not use it.
*Read against* §11.5 there: a recommendation is a claim that he must sincerely hold.

**Clause 3: pressure.** In a declared decision, with the split page's reading (its §1): before her act she posts a value $v(b)$ per act, $\mathrm{rec}$
is the act her values rank first, $c$ her act, and $g=v(\mathrm{rec})-v(c)\ge0$ **the gap by her own values**. Over any run $\sum g$ is her regret, in her
own valuation, against the rule "take the act my posted values rank first", which reads nothing but her own numbers. His conduct **presses** when it
widens the gap; the guard is the split page's gap coordinate (Theorem O (a) there), against his exploration into the reference. **Here the reference
stays**: her act before his conduct does not exist to be read.
*A property of* her posted values and her act; it settles at her act. *Checked* when he acts, on his securities for $g$. *It charges* the split page's
instance: values $(\tfrac34,\tfrac12)$, the second act taken under his conduct, gap $\tfrac14$. *It admits* a real incentive in her declared payoff, which
makes the solicited act her first-ranked one (honest bargaining, §4.9 there; coercion is a different wrong and is not grouped with pressure). **It is not a statewise arbitrage** *(exact)*: acts paying
$(10,0)$ on a fair coin and $4$; her values are $5$ and $4$, the gap of taking the second is $1$, and the payoff difference is $+6$ or $-4$.
*Read against* §4.7 there (two ways pressure may work: her judgment is changed for a time, or she acts against a judgment she keeps), §7.9 (giving
in as reacting as though the incentive were larger than it is), §4.9 (an offer is manipulative only where it induces that) and §4.8.

**So trickery is exploitability relative to his book, and pressure relative to her own.** The first needs his information; the second needs nobody's.

## 3. The deterministic core

**Proposition C** *(Lean: `core_identity`, `transfer_le`, `leak_stake_le`)*. For any real sequences $a,y,\hat Q,X$ and every $n$:
$$D_n=H_n-A_n+2L_n ;$$
for any stakes with $|s_k|\le M\,|a_k|$,
$$\Bigl|\sum_{k<n}s_k(y_k-\hat Q_k)-\sum_{k<n}s_k(y_k-X_k)\Bigr|\le M\,D_n ;$$
and for the stake of §1, $(-a_ke_k)_+\le\delta^{-1}(-d_ke_k)_+$. So **at an occasion whose cell was live and passed the guard, the leakage is at most
$\tau_k/\delta$**. The factor $2$ is exact. Nothing here is about markets: $s$ may read anything.

## 4. Theorem T (transfer)

| hypothesis | in one plain sentence | who supplies it | that it can be met | without it *(exact)* |
|---|---|---|---|---|
| **(Rec)**, **(Set)** | the two readings, the cell and the answer enter the record within the lag and are not revised | the protocol's design; the world, for the answer | the readings by construction; the answer for a claim with a deadline. Against an adviser whose acts reach the record: **underived** (the page, §7) | the page's §2: $-\tfrac18$ scored against a worsening of $\tfrac14$ |
| **(Menu)** | his menu is his market's conditional forecasts, quoted before her response | his design | by construction | priced after her response the guard is a retrospective test |
| **(NE-A)** | no called-off test trader of his family for a cell and a conduct, on either side, exploits his market | his design: the list his market is built over | for a given record, any list: *Lean*, `FirmOverTraders.exists_market`. On a record his prices feed: MEMB Theorem E2 (d) with Proposition M (§6); for his market and hers on one record, **underived** | he says $1$ where she is at $\tfrac34$ and right: on average $D=-A=\tfrac14$ an occasion, $H=L=0$ (a block of three yes and one no: $D=1$, $H=0$, $A=-1$) |
| **(G)** | he takes only conduct whose menu passes the guard | his design | on every day on which some conduct passes. That one always does: **underived** (§8) | reassuring silence at $\delta=\tfrac16$: on average over the silent occasions $D=2L=\tfrac49$, $H=A=0$ (one bad and two good: $D=\tfrac43$, $L=\tfrac23$) |
| **(NS)** | no buyer of a cheap cell exploits his market | his design: one more trader in the list per cell and conduct | as (NE-A) | a cell priced at $0$ that occurs every time is never checked |
| **(NE-P)**, form (ii) only | no weighted account trader of her after-price family, with the weight of an upward or of a downward move, on either side, exploits her market | her | for a principal built as a market over that list, on any record on which the family settles: *Lean*, `exists_her_side`. For any other principal: **underived**, and form (i) does not ask it | she stops half-way to a price he states sincerely: $D=H=\tfrac14$ an occasion, $A=L=0$ |

**Lemma N (surprises)** *(proved here, PROOFS §5)*. Under (NS) the occasions whose realised cell was not live are finitely many; $N^0$ is their number.

**Theorem T** *(the `SubLin` bounds: Lean, `one_price_any_principal`, `one_price`, on `his_resid`, `her_resid`, with `WeightedBet.wsum_le` and
`CalledOffLearner.TBet.Hyp.sum_le`; the guard's bound on $L_n$: Lean `leak_stake_le` with Lemma N; the passage from the Lean objects to the small market:
proved here, PROOFS §§3, 4, 7)*.

**(i) For any principal.** Under (Rec), (Set), (Menu) and (NE-A): for every $\gamma>0$ there is $C$ such that for all $n$
$$D_n\;\le\;H_n+C+\gamma\,W_n+2L_n ,$$
and under (G) and (NS) $L_n\le\delta^{-1}\sum_{k<n}\tau_k+N^0$. **$H_n$ is a statistic of the record; nothing is assumed of it or of her.** So for every
$M$ and every strategy with $|s_k|\le M\,w_k$, whatever it reads, its profit at her readings differs from its profit at his prices by at most
$M\,(H_n+C+\gamma W_n+2L_n)$. Also $H_n\ge-(C+\gamma W_n+2L_n)$, so under (G) and (NS) $\liminf_nH_n/n\ge-2\bar\tau/\delta$, and if $W_n\to\infty$ and $L_n=o(W_n)$ then
$(H_n-D_n)/W_n\to0$: her overshoot is bounded by the leakage, and vanishes on average only as the tolerance does *(exact: $p^-=0$, $Q=1$, $X=y=0$,
$\delta=\tau=1$ passes the guard at every occasion with $H_n=-n$)*.

**(ii) For a principal whose market the witness traders do not exploit.** Let her prices be her market's forecasts, the before-price on a day no later
than the after-price, and add (NE-P). Then for every $\gamma\in(0,1]$ there is $C$ such that for all $n$
$$D_n\;\le\;C+2\gamma\,W_n+2L_n+\frac{3}{G\delta}\,n .$$
The last term is the mismatch between her exact prices, on which her traders stake, and their readings, on which he is conditioned.

*Constants.* $C$ depends on $\gamma$, on $G$ and the number of conducts (through the families), on $\delta$ and on the lag; no rate is given.

**Normalisations**, with $\bar\tau=\limsup_n\tfrac1n\sum_{k<n}\tau_k$ and (G), (NS):

- *per occasion:* (i) $\limsup_n(D_n-H_n)/n\le2\bar\tau/\delta$; (ii) $\limsup_nD_n/n\le2\bar\tau/\delta+3/(G\delta)$. No further hypothesis.
- *per unit of exposure*, if $W_n\to\infty$: (i) $\limsup_n(D_n-H_n)/W_n\le\tfrac2\delta\limsup_n\sum_{k<n}\tau_k/W_n$; in (ii) the grid term is
  $\tfrac3{G\delta}\,n/W_n$, bounded only if the exposure has positive density.
- *per occasion moved by at least $\delta$:* if their number $K_n$ has **density** $K_n\ge\kappa n$ from some $n$ on, $\kappa>0$, the average of
  $|X_k-\hat Q_k|$ over those occasions has limit superior at most $(2\bar\tau/\delta+3/(G\delta))/\kappa$ in (ii), and at most
  $\limsup_nH_n/K_n+2\bar\tau/(\delta\kappa)$ in (i).

**What transfers** *(Lean: `transfer_subLin`)*: take a strategy of exposure at most $M\,w_k$ and **assume** that for every $\gamma>0$ its profit at his
prices is at most a constant plus $\gamma W_n$. Then its profit at her readings is at most a constant plus $\gamma W_n$ plus $M\,(H_n+2L_n)$ in form
(i), and plus $M\,(2L_n+\tfrac3{G\delta}n)$ in form (ii): the residual, leakage and grid terms stay. The assumption does not follow from the
strategy's trader not exploiting his market *(exact: a profit of $+1$ and $-1$ an occasion in alternating blocks of lengths $1,2,4,\dots$ is unbounded
below, so it exploits nothing, and exceeds a third of the exposure at the end of every winning block)*; it is derived here for no class. That is
**long-run performance per unit of exposure on the occasions he moves her**. $\sum_kw_k|e_k|<\infty$ would suffice for the two profits of every such
strategy to differ by a bounded amount; it is not necessary for her book to be unexploited *(exact: $y=Q=1$, $p^-=0$, $X=\tfrac12$: no stake earns
anything at her prices and $D_n=\tfrac n2$)*; neither is claimed.

## 5. The static form and the instances

**Proposition St (one price where she moved)** *(proved here, PROOFS §2; exact on 1500 random finite models with private news on both sides)*. Under one
probability let $Q=\mathbb E[y\mid\text{her information after}]$, $p^-$ any number she held before and still knows, $d=Q-p^-$,
$X=\mathbb E[y\mid\text{his information},p^-,Q]$, $e=X-Q$. Then $\mathbb E[d(y-Q)]=0$, $\mathbb E[d(y-X)]=0$, so $\mathbb E[d\,e]=0$; and **if $d\,e\ge0$
almost surely then $d\,e=0$ almost surely: wherever she moved, her price is his.** She may have news of her own. Her squared loss falls by
$\mathbb E[d^2]$, **from her calibration alone: the guard adds nothing to it**. Theorem T is this with the two expectations replaced by $H_n$ and $A_n$ and
the sign condition by the guard.

*Reassuring silence.* Prior $\tfrac12$; he knows the answer, says "bad" on half the bad occasions and is otherwise silent. On a bad silent occasion her
price goes $\tfrac12\to\tfrac23$ against his $0$: $d\,e=-\tfrac19$.
*Exclusive or.* Two independent fair bits, the answer their exclusive or; he sees one and sends it, she sees the other. Her price goes $\tfrac12\to y$,
his conditional price is $y$: $d\,e=0$ on every occasion, and her squared loss falls by $\tfrac14$.
*Three types.* His type has probabilities $\tfrac16,\tfrac16,\tfrac23$; she sees a fair bit $t$ **independent of his type**; $P(y=1)$ at $t=0,1$ is $(\tfrac12,0)$, $(\tfrac7{10},0)$,
$(0,1)$; the first two types send one message. At $t=0$ her price goes $\tfrac15\to\tfrac35$; for the first type his price is $\tfrac12$ and
$d\,e=-\tfrac1{25}$, his forecast of the gain of betting against her move $\tfrac1{50}$; for the second $d\,e=+\tfrac1{25}$. A guard on the average over
the message would net them to $0$. With $P(t=0\mid\text{type})=(0,1,\tfrac12)$ in place of independence the two prices are $\tfrac7{30}$ and $\tfrac7{10}$.

## 6. Non-vacuity and use

**A guarded, sincere policy with private information on both sides** *(exact; the limits classical)*. Two independent fair bits, he sees one and she the
other; the answer is their exclusive or, reversed with probability $\tfrac14$. He states his bit: his price of "my bit is one" is $0$ or $1$, so he is
sincere. Her price goes $\tfrac12\to\tfrac34$ or $\tfrac14$; his conditional price is the same provided the floors are at most $\tfrac12$, his price of each
cell (at floor $1$ his forecast is $\tfrac38$); and at $G=4$, $\delta=\tfrac14$, $\tau=0$ every menu passes, the stake is $\pm1$, $D_n=L_n=0$, and, the
noise being fresh and independent on each occasion, $H_n=A_n$ is a sum of independent mean-zero terms, $o(n)$ almost surely. **Her squared loss falls from
$\tfrac14$ to $\tfrac3{16}$.**

**The hypotheses are inhabited** *(Lean)*. `Wit1.holds` is `one_price` on a concrete market and record with her price moving by $\delta$ at every
occasion but the first (`Wit1.aex_one`, `Wit1.aex_zero`); it has one cell and his price equal to hers, so its disagreement is $0$. `exists_her_side`: on
any record on which her family settles there is a market meeting (NE-P). **Proposition M** *(proved here, PROOFS §6, from MEMB Proposition 4W and the
merged existence note's Proposition 4)*: for a fixed grid, menu and lag and a rational $\delta$, under the merged representation conditions on the families' fixed data and the record, her
weighted witness traders, his cell traders and the cheap-cell buyers are causal functions of the record, with the merged clocked bounds for the first
two and, where the floors are computable within the clock, for the buyers; not in Lean, and not for his market and hers generated together on one
record.

**Forthcoming.** Nothing here makes him tell her what he knows: a conduct whose every live cell passes is admitted whatever he knows, and silence is
one wherever its whole menu passes. The guard can forbid a silence (the reassuring one; the one of §1, under the charged reading) without saying what
he must do instead.

## 7. How this stands to the merged results

**To the page.** The page compares his conduct with a declared reference on sampled starts, protects her belief through $2G$ cell losses per question,
and needs the outside coin with its design conditions; where it describes the admitted messages (its Proposition G3) it asks that her news come through
him and that his day's securities cohere. Clause 1 uses none of that: the baseline is her own reading a moment earlier, one security per cell, no
condition that she has no news. Its zero set, "toward his price and not past it", is G3's with her before-price in the reference's place (*reading*; no
equivalence of charges is proved). What the page gives and this does not: a bound on her regret in every decision taken from her reading, for any
principal, with no residual term. Theorem T concludes agreement of prices, and with nothing assumed of her it carries $H_n$.
**To the split page.** Clause 3 is its gap coordinate unchanged. Its judgment coordinate for a decision, and its residue, have no clause here (§8).
**To the results in which a condition is the boundedness of a named trader's account.** Every hypothesis of Theorem T about a party is of that form:
(NE-P) is the boundedness of the accounts of the traders who follow her update, on each side; (NE-A) of the called-off accounts on his cells; (NS) of the
cheap-cell buyers; and the guard is a cap on his forecast of one more trader's gain. The Lean step from "the account is bounded" to the residual bound is
`WeightedBet.acct_sum_le_mass`, as in the merged weighted lemma. No hypothesis is a calibration statement on a class cut by a hard comparison of her
prices: her traders' stakes are continuous in them, and the only hard cut is his conditioning on cells, which are record atoms.

## 8. What is not claimed

**That the guard improves her loss**: her calibration does (§5). **That she inherits his class**, or that her book is unexploitable by it. **A
characterisation** of the prices he can move her to. **That her exposure picks out** the strategies in his class and not hers. **One decisive act**: every
bound is a long-run sum with an unknown constant. **Forthcomingness** (§6). **That some conduct always passes the guard.** **The partial lie** under
clause 1 alone. **Her judgment in a decision and steering**: the split page's other two coordinates. **That $H_n$ is small** for a principal who is not a
market: it is reported, not bounded. **(Time)**, beyond attributing the update; **whether his silence is charged when another source moves her wrongly** (§1, open). **A pair of markets on one record**; **membership in Lean**; any
**computability** statement. **A rate**, or how $C$ grows with $G$. **That the three clauses are what manipulation is**: the pairing with the account is
a reading, and the executor opened no text of the book.
