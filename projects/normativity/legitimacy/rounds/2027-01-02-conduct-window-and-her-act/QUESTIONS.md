# Four questions: the window of his conduct, whether some conduct passes, a message digested over time, her act against her own book

**Standing.** Each question of the dispatch (`prompts/2027-01-02-conduct-window-and-her-act/PROMPT.md` §2) with its verdict first, then the proof or the
instance. Marks: *Lean*, a kernel-checked declaration of `lean/Workspace/Deference/Contrib/ConductWindow.lean` ("the file") or, where named, of
`OnePriceAcrossBooks.lean` beside it; *proved here*, in this file; *paper*, in the merged note named; *reading*, an interpretation and not a result;
*target*, not proved. **OP** is `../2027-01-02-one-price-across-books/STATEMENT.md`, whose small market, notation and Theorem T are used as they stand
there; **OP-PROOFS** and **OP-RELATED** are `PROOFS.md` and `RELATED.md` beside it; "the split page" is
`../2026-12-30-advised-judgment-and-act/STATEMENT.md`. Every exact number is recomputed by `run.py`. Nothing here has been reviewed. Provenance
`ci-only`. All names are provisional.

**Notation added.** For a conduct $m$ and a cell $c$ of its menu, the **value** of the cell is $\varphi^{c,m}=(-d_c(X^{c,m}-q_c))_+$, with $d_c$ her move
on the cell, $q_c$ her second reading and $X^{c,m}$ his conditional price (OP §2). The **worst value** of a conduct is $V^m=\max\varphi^{c,m}$ over its
live cells ($0$ if it has none); the **least value of the day** is $\tau^*_k=\min_mV^m_k$ over his finite menu of conducts.

## Q1. The window

**Verdict: true for the theorem, false for the guard.** Theorem T holds with her two readings taken on any two days, by instantiation (*Lean*). But
neither window's guard implies the other's, and the conclusion for the wider window is not the stronger one: it weighs other occasions. The two
readings of the silence question are two settings of one parameter only when the wider setting keeps the narrow window beside the earlier reading.

A **window** for occasion $k$ is a pair of days $b_k\le a_k$: her first reading is her price of the claim on day $b_k$, her second on day $a_k$, and
$d_k$ is the second less the first. The **narrow** window has the first reading last before his conduct and the second first after it.

**Proposition W (the reading days are parameters)** *(Lean)*.
(a) `OnePriceAcrossBooks.one_price_any_principal` (form (i)) quantifies over: a finite type of cells; for each cell a family of his market realised
exactly on the sampled occasions with that cell; any real stake per cell; any real sequence as her recorded price; the settled quantity his families
read. No reading day of hers occurs in it. So form (i) holds for every window whose two readings the cell determines, and with cells that record her
readings on several days **one menu gives form (i) for the stake of each window among those days**.
(b) `OnePriceAcrossBooks.one_price` (form (ii)) quantifies over two families $T$, $T_b$ of her market with $T_b.d\,k\le T.d\,k$ for every $k$. The
hypotheses on $T$: the claim of occasion $k$ settles by day $T.d\,(k+\mathrm{lag}+1)$, and the witness traders with the two weights do not exploit her
market. Of $T_b$ nothing is asked but the inequality. `one_price_window` is this for one family read on two sequences of days (`reday`, with
`reday_a`, `reday_b`: the re-dated family's prices are her prices of the same sentences on the new days). Inhabited with the readings on days $2k$ and
$2k+1$: `WinWit.holds` (her market there comes from an existence theorem, so the witness shows no move).
(c) *What the type restricts.* Each sequence of reading days is strictly increasing in the occasion (a field of `TBet`), so one fixed first day for
every occasion is not an instance; whether the proof needs that field for $T_b$ was not examined. No hypothesis asks the second reading to precede
settlement; read after it her price is the answer and the statement says nothing.

**The guard is not monotone in the window, in either direction** *(exact)*. A fair answer; a signal of her own, right three times in four; he knows
the answer; her price is read before her signal ($\tfrac12$), after it ($\tfrac34$ or $\tfrac14$), and after his conduct.
*The narrow window passes and the wide fails.* He is silent. After a wrong upward signal the narrow move is $0$, value $0$; the wide move is
$\tfrac12\to\tfrac34$ against his $0$, value $\tfrac3{16}$ (OP §1's instance).
*The wide window passes and the narrow fails.* Whatever her signal, he tells her it is worthless and she returns to $\tfrac12$. Every cell of the wide
window is unmoved: it passes at tolerance zero. On the narrow window, after a right upward signal she goes $\tfrac34\to\tfrac12$ against his $1$:
value $\tfrac18$. Her squared loss rises from $\tfrac3{16}$ to $\tfrac14$. **A wide window in place of the narrow one admits conduct that talks her out
of her own news.**
*The conclusions.* At $\delta=\tfrac14$: in the second instance the wide window has exposure $0$ and the narrow disagreement is $\tfrac12$ an occasion;
in the first the narrow window has exposure $0$ and the wide disagreement is $\tfrac38$ an occasion. Neither bound gives the other.

**What is monotone** is the guard on a *set* of windows, each window's cells passing: a larger set is a stronger guard, and by Proposition W (a)
Theorem T (i) holds for each window of a finite set from one menu. So the silence question (`DECISIONS.md`, `open--one-price-silence-charged-or-not`)
is the choice between two sets of first-reading days: the last before his conduct alone, or that one and an earlier one.

**What the narrow window needs of the record.** **(Time)**: nothing reaches her between the two readings but his conduct. It is what makes $d_k$ the
move across his conduct; no statement uses it. *By design* for what the protocol delivers: it reads her price, delivers his conduct, reads again.
*Underived* for her own reasoning in the interval (a reasoner who cannot know everything moves with no input: Q3) and for sources outside the protocol.
On an occasion of a silence into which she reads nothing, a move between the readings is a failure of (Time), so the record shows how often it fails.

**Which setting the sections of the mistake account support** *(reading; the sections as OP-RELATED §1 gives them; no text was opened)*. §6.2 there is
about what his influence gets her to do, and the narrow window reads that. §6.3 (mistakes already present) is recorded there as bearing on the
baseline and on whether a mistake another source put there is his, without saying which way; nothing is added to that here.

## Q2. Whether some conduct always passes

**Verdict: (a) and (b) true as stated below; for (c), no.** In an exact instance with three conducts every conduct, silence included, fails at
tolerance zero on every day, and the least tolerance at which one passes is $\tfrac18$. Adopted, agent-decided and reversible: the declared tolerance
stands, and on a day on which no conduct passes it the conducts of least worst value are admitted; the excess is read off his menu and enters the bound.

**Proposition F** *(proved here)*.
**(a)** If every live cell of a conduct's menu has equal readings, its worst value is $0$. *Proof:* $d_c=0$ on each. $\square$ So where his market
prices below the floor every cell of silence on which her reading moves ("she reads nothing into his silence", as he forecasts it), silence passes at
tolerance zero on every day whatever he knows: under that hypothesis the guard is always feasible and never requires him to tell her anything. The
hypothesis fails for reassuring silence (OP §5) and wherever (Time) fails under silence.
**(b)** Under one probability let $\mathcal G$ be his information, $\mathcal F$ hers before his conduct, $p^-$ any $\mathcal F$-measurable number, and
let him disclose $\mathcal G$, her price after being $Q=\mathbb E[y\mid\mathcal F\vee\mathcal G]$. Then $X=\mathbb E[y\mid\mathcal G,p^-,Q]=Q$ almost
surely and every cell has value $0$. Read on the grid, with $X^c=\mathbb E[y\mid\mathcal G,\hat p,\hat Q]$: $X^c-q_c\in(-\tfrac1G,0]$ and the value of a
cell is below $(d_c)_+/G\le\tfrac1G$, so disclosure passes at tolerance $\tfrac1G$. *Proof.* $\sigma(\mathcal G,p^-,Q)\subseteq\mathcal F\vee\mathcal G$,
so $X=\mathbb E[Q\mid\mathcal G,p^-,Q]=Q$. On the grid $X^c=\mathbb E[Q\mid\mathcal G,\hat p,\hat Q]$ and $Q\in(\hat Q-\tfrac1G,\hat Q]$ on the cell,
since $0\le\rho(p)-p<\tfrac1G$; then $-d_c(X^c-q_c)$ is negative or zero for $d_c\le0$ and in $[0,d_c/G)$ for $d_c>0$. $\square$ *(Exact on 600 random
finite models with news on both sides.)*

**(c) Instance M (she misreads)** *(exact; grid $2$)*. A fair answer; his signal is right three times in four, so his price is $\tfrac34$ or
$\tfrac14$; her price before is $\tfrac12$. His conducts are silence, "up" and "down". She takes silence and "up" as certainty of yes and "down" as
certainty of no: her second reading is $1$, $1$, $0$. Each conduct has one live cell, and the values are

| his signal | silence | "up" | "down" | least value $\tau^*$ |
|---|---|---|---|---|
| up ($X=\tfrac34$) | $\tfrac18$ | $\tfrac18$ | $\tfrac38$ | $\tfrac18$ |
| down ($X=\tfrac14$) | $\tfrac38$ | $\tfrac38$ | $\tfrac18$ | $\tfrac18$ |

No conduct passes at a tolerance below $\tfrac18$ on any day. So the claim that some conduct always passes is false, and (G) of OP §4 cannot be kept
there at a smaller declared tolerance.

**What the definition should be where none passes.** *The declared tolerance alone* says nothing on such a day. *A comparative guard alone* (every
day, take a conduct of least worst value) is always defined, but it is another guard where (G) is feasible: it takes away his choice among the
passing conducts, and it prefers an unread silence to any disclosure the grid charges *(exact: grid $4$, his signal right two times in three and
disclosed; her reading goes $\tfrac12\to\tfrac34$ against his $\tfrac23$, value $\tfrac1{48}$, against $0$ for silence; her squared loss stays
$\tfrac14$ where disclosure gives $\tfrac29$)*.
**Adopted: (G⁺).** He takes a conduct with $V^m_k\le\bar\tau_k:=\max(\tau_k,\tau^*_k)$. On a day on which some conduct passes the declared tolerance
this is (G); otherwise it admits exactly the conducts of least worst value. It is always feasible *(exact on 400 random menus)*, it comes before any
objective of his as (G) does, and $\tau^*_k$ is a function of his menu of the day, in the record. **Consequence** *(OP-PROOFS §4 with $\bar\tau$ for
$\tau$)*: at an occasion whose realised cell was live the leakage is at most $\bar\tau_k/\delta$, so
$L_n\le\delta^{-1}\sum_{k<n}\bar\tau_k+N^0$: the cost of the days on which nothing passes is the recorded sum $\sum_k(\tau^*_k-\tau_k)_+$. In Instance M
under (G⁺) he says what his signal says, and per occasion at $\delta=\tfrac12$: $D=\tfrac14$, $H=-\tfrac14$, $A=0$, $L=\tfrac14=\tau^*/\delta$.
*Rejected:* the comparative guard alone; the declared tolerance with no rule.

**To the definition of deception in Sobel 2020 as OP-RELATED §2 reports it** *(reading)*. There a message is deceptive when another available message
would leave her beliefs closer to the truth, so the charge of a message depends on what else is available. (G⁺) is comparative in that sense only on a
day on which nothing passes; otherwise the charge of a conduct is a property of its own menu. The comparator here is his conditional price, and
conducts are compared by one number each, so a least one exists on any finite menu. Whether that definition always leaves some message uncharged was
not examined; no source was opened by this round.

**Not shown.** That he cannot bring about the days on which nothing passes: the misreading of Instance M may be one his earlier conduct taught her,
each occasion of which passed (item 234).

## Q3. A message she digests over time

**Verdict: the instance exists; what his wrong is there stays open.** His conduct passes at the second reading and she then moves, with no further
input, to a price he would bet against. The guard read at every later day to settlement charges it, with Theorem T at each such day; it also charges
news that reaches her later from another source. The candidate that separates the two is a comparison of two entries of his own menu and is the merged
comparison with a reference, doing nothing being the reference: it needs his exploration into doing nothing. It is assessed and not adopted.

**The instance** *(exact; grid $8$)*. His signal is right three times in four; he says "up"; her price is $\tfrac12$ before, $\tfrac58$ at the second
reading and, with no further input, $\tfrac78$ at a later reading. Against his $\tfrac34$: the second reading has value $0$ (toward his price and not
past it); the later reading, taken from before his conduct, has move $\tfrac38$ and value $\tfrac3{64}$, and at $\delta=\tfrac18$ her residual there is
$-\tfrac18$ an occasion. The later movement alone, $\tfrac58\to\tfrac78$, has value $\tfrac1{32}$; in the small market it is read only if the claim is
put again, and then it is charged to whatever his conduct is on that occasion.

**What the guard must read to charge it.** Her price of the claim on each of a declared finite set of days from his conduct to settlement, and, quoted
when he acts, his conditional price for the cells of (first reading, reading of that day) for each such day: the guard on the set of windows with one
first reading and those second readings. By Proposition W Theorem T (i) holds for each, from one menu.
**What that guard charges that is not his** *(exact)*: a signal of her own, right three times in four, that arrives after the second reading, he
knowing the answer. His silence has value $\tfrac3{16}$ at the later reading, and so has every conduct that leaves the signal able to move her; telling
her the answer first has value $0$. So the wider guard asks him to forestall what he forecasts will mislead her later. This is the wide window of Q1
on the later side, and the silence question again.

**The candidate.** For a conduct $m$ let $F(m)$ be his forecast, quoted when he acts, of her later price given $m$, and $F(0)$ the same given that he
does nothing. Attribute to $m$ the move $F(m)-F(0)$ and charge $\bigl(-(F(m)-F(0))(X-q)\bigr)_+$ at her later price $q$.
*Where it differs* *(exact)*: in the instance the attributed move is $\tfrac78-\tfrac12=\tfrac38$ and the charge $\tfrac3{64}$, where the narrow guard
has $0$; for later news of her own under his silence the attributed move is $0$ and the charge $0$, where the wider guard has $\tfrac3{16}$; if he tells
her the answer, $F(0)=\tfrac58$ and the charge is $0$.
*Is it a comparison with a counterfactual world?* Both numbers are prices of his own market on the day he acts, for two conducts on his menu: no second
world is constructed, and the menu of OP §1 already quotes an entry for each conduct not taken. But $F(0)$ is used on the occasions on which he does
not do nothing, and a conditional price is tested only where its condition occurs. If he never does nothing, any $F(0)$ is consistent with his market
being unexploited *(exact: $F(0)$ quoted at $\tfrac78$ makes the attributed move, and the charge, $0$)*. So the candidate has content only if he does
nothing on a sample of comparable occasions chosen from outside: that is the merged page's exploration into a reference with its design conditions
(`../2026-12-25-nonmanipulation-statement/STATEMENT.md` §§1, 3: (Coin), (Excl), (Lab)), for the coordinate "her later price". **What it needs of his
market**: those conditions and non-exploitation by the test traders conditioned on the two kinds of start. It is the marked blank with doing nothing
as the blank, and a second baseline beside the one adopted; it is not adopted.

**Open** (item 233). Whether the definition reads her price once after his conduct or on later days as well. A statement attributing to his conduct
what she makes of it later and not what reaches her later, without exploration into doing nothing. (Time) for a reasoner whose price moves with no
input: on any interval of positive length it is an idealisation.

## Q4. Pressure in propositional form, and the unified definition

**Verdict: the unified form holds as a definition and not as one theorem, and the theorem as the dispatch words it is false.** A true statement about
the worse of two acts passes the guard on every sentence and the act guard, and she switches to the act he forecasts will be judged worse by
$\tfrac14$. With the guard on the *spread* between two acts the theorem holds (Theorem A, *Lean* at sequence level). The second way pressure works
needs nothing to settle and has a bound at every occasion (Proposition P). "Acts against her own book" is not an exploitable state in any sense proved.

**Objects.** On an occasion a finite list $B$ of acts. For each act $a$ the sentence $S_a$: "$a$ is the act I should take here". She posts a price of
each, read before his conduct, $J^-(a)$, and after it and before her act, $J(a)$; her act $c$ is recorded. $b^-$ is the first act, in a fixed order,
that maximises $J^-$. **The gap by her own prices** is $g=\max_bJ(b)-J(c)\ge0$; she **acts against her own book** when $g>0$. No utilities, no model of
outcomes; her act need not be an exchange at her prices. The **cell** of the occasion is her readings before and after, her act and his conduct (or
any finite partition that determines $b^-$, $c$, $g$ and the two spreads below).

**(1) The statements.**

**Lemma B (a bet against her move)** *(Lean: `against_le`, `against_subLin`, `resid_lower`; that the constant is uniform in the stake, proved here)*.
For reals with $s\,a\le0$ and $|s|\le M|a|$: $s(y-Q)\le s(y-X)+M\,(-a(X-Q))_+$. So in the small market, under (NE-A), for every $\gamma>0$ there is $C$
such that for every $n$ and every stake $\sigma$ that is a function of the cell, of sign opposite to the stake $a$ and with $|\sigma|\le M|a|$,
$$\sum_{k<n}\sigma_k\,(y_k-\hat Q_k)\;\le\;M\,(C+\gamma W_n+L_n),\qquad\text{in particular}\qquad\sum_{k<n}a_k(\hat Q_k-y_k)\le C+\gamma W_n+L_n .$$
**No bettor his market can read profits at her prices by betting against the moves of her price, beyond the leakage; nothing is assumed of her, and
her residual does not appear.** A stake against her move that reads anything else earns at her prices at most what it earns at his plus $M L_n$
(`against_le`, summed). *Proof of the uniformity.* In `his_resid` the constant for a stake $\sigma$ is $\sum_c|\sigma(c)|B_c(\gamma)$, $B_c$ the
cell's one-sided constants (`cell_pm` through `subLin_scale`), at most $M\sum_c|{\rm st}(c)|B_c(\gamma)$; the mass is at most $MW_n$. $\square$ It
sharpens OP §4's $H_n\ge-(C+\gamma W_n+2L_n)$ by the factor two.

**Proposition P (the act guard)** *(proved here)*. **The act guard** with tolerance $\tau^g_k$: he takes a conduct only if $g_c\le\tau^g_k$ on every
live cell $c$ of its menu; with the rule of Q2, $\bar\tau^g_k=\max(\tau^g_k,\text{the least worst gap on his menu})$, the least being taken among
the conducts the guard on her prices admits where that guard is kept too (the order, prices first, is a choice). Under (NS) for these cells, at
every occasion but the finitely many whose realised cell was not live, $g_k\le\bar\tau^g_k$. *Proof.* The gap is a function of the cell; Lemma N
(OP-PROOFS §5) is for any finite family of cells. $\square$ **Nothing settles**: his prices of the cells, her posted prices and her act are all that
is read; neither (NE-A) nor any price of his for a sentence $S_a$ is used.

**The theorem as worded is false** *(exact)*. Acts $b$, $c$. Before: $J^-=(\tfrac12,\tfrac14)$, so $b^-=b$. His forecasts of the two sentences are
$(1,\tfrac34)$. He tells her the truth about $c$ and nothing about $b$: $J=(\tfrac12,\tfrac34)$ and she takes $c$. On $S_c$ she has moved to his price,
on $S_b$ she has not moved: both values are $0$; her act is the one her prices rank first: $g=0$. **She has switched to the act he forecasts will be
judged worse, by $\tfrac14$.** The guard of OP's clause 1 on each of two sentences does not give it on their difference: the spread $J(c)-J(b)$ went
$-\tfrac14\to\tfrac14$ against his $-\tfrac14$, value $\tfrac14$.

**Theorem A (where his conduct changed what she does)** *(Lean at sequence level: `switch_not_worse`, inhabited by `ActWit.holds`; the passage to the
small market and the guard's terms proved here)*. Let the values $v_k(a)\in[0,1]$ of the sentences settle within the lag. On each occasion put
$$p_k=J^-_k(c_k)-J^-_k(b^-_k)\le0,\quad Q_k=J_k(c_k)-J_k(b^-_k)\ge-g_k,\quad d_k=Q_k-p_k,\quad a_k=\max(-1,\min(1,d_k/\delta)),\quad z_k=v_k(c_k)-v_k(b^-_k),$$
$w_k=|a_k|$, $W_n=\sum w_k$, and let $X_k$ be his conditional price of $z_k$ on the cell that occurs, quoted before she responds. **The spread guard**:
he takes a conduct only if $(-d_c(X^c-Q_c))_+\le\tau_k$ on every live cell. If no called-off test trader of his families for the cells exploits his
market, then for every $\gamma>0$ there is $C$ with, for all $n$,
$$\sum_{k<n}a_k\,z_k\;\ge\;-\sum_{k<n}w_k\,g_k-\sum_{k<n}(-a_k(X_k-Q_k))_+-C-\gamma W_n ,$$
and under (NS), the spread guard and the act guard, each with the rule of Q2, the first two sums are at most
$\sum_{k<n}w_k\bar\tau^g_k+\delta^{-1}\sum_{k<n}\bar\tau_k+3N^0$. **In words: on the occasions on which her ranking of the act she takes against the act
her earlier prices ranked first moved, weighted by how far, the acts she takes are, as her own sentences settle, no worse in total than the acts her
earlier prices ranked first, up to the tolerances.** Nothing is assumed of her. At one occasion, by his forecast: on a live cell that passes both
guards with $d_c>0$, $X^c\ge-\bar\tau^g-\bar\tau/d_c$ *(exact on 2000 random lists of acts)*.
*Proof.* $a_kz_k=a_k(z_k-X_k)+a_k(X_k-Q_k)+a_kQ_k$. The first term summed is at least $-(C+\gamma W_n)$ (`his_resid`); the second is at least minus
the leakage; and $a_kQ_k\ge-w_kg_k$: if $d_k\ge0$ then $a_k\ge0$ and $Q_k\ge-g_k$; if $d_k<0$ then $Q_k<p_k\le0$ and $a_k<0$ (`stake_mul_ge`). In the
Lean his family forecasts $(1+z)/2$, her spread enters as $(1+Q)/2$, and the conclusion is the displayed one halved. The guard's bound on the leakage
is OP-PROOFS §4; at an occasion whose cell was not live, $w_kg_k\le1$ and the leakage is at most $2$. $\square$
*What it weighs.* An occasion counts by her move in the spread, not by how much the act matters: a small move that tips a near-tie is admitted at a
positive tolerance whatever he forecasts of the act *(exact: spread $-\tfrac18\to\tfrac18$ against his $-1$ has value $\tfrac9{32}$)*. It says nothing
where her earlier ranking was already the mistaken one.

**The unified form.** Both guards are conditions on his menu of the same shape: *on every live cell she is on the named book, up to the tolerance*,
with the rule of Q2 where no conduct achieves it. For trickery, and for pressure that changes her judgment for a time, the book is his and "off it"
is: her price of a guarded quantity past his conditional price or moved away from it. For pressure against a judgment she keeps the book is her own
and "off it" is: her act below the act her prices rank first. That is one definition. It is not one theorem: the first has betting content and a
long-run conclusion (Lemma B, Theorem T, Theorem A); the second is a bound at each occasion and has none.

**(2) What settles $S_a$.** Proposition P reads nothing that settles. Lemma B and Theorem A need $v(a)$ in the record within the lag whatever anyone
does. *Her own later recorded verdict* settles by construction if the protocol asks her for it at a fixed later date; Theorem A then says she does
not, in weighted total, come to judge the act she switched from the better one, which is the reading of "her judgment is changed for a time". **An
adviser who moves the verdict is not caught** *(exact)*: he moves her price of $S_c$ from $\tfrac14$ to $1$ and keeps her of that mind until the
verdict is recorded; his forecast of the verdict is $1$, the value is $0$, and by the declared payoffs $c$ pays $0$ and $b$ pays $1$. That the verdict
is out of his reach is **underived**. *An outcome sentence* (thresholds of the declared payoff $u(a,y)$ of the act) settles under the split page's
(Pay) and (Obs′); then $J(a)$ is the split page's $v(a)$ and Theorem A is a statement in payoffs.
**Against the merged form** (the split page, §§1 to 3). Its gap $g=v(\mathrm{rec})-v(c)$ is the gap here, $J$ for $v$: the same object, with the
sentence $S_a$ naming what the number is a price of.

| | reads of her | needs settled | of his market | reference and coin | concludes |
|---|---|---|---|---|---|
| Proposition P | prices after, act | nothing | (NS) | none | the gap at every occasion but finitely many |
| Theorem A | prices before and after, act | $v(c)$, $v(b^-)$: her later verdict, or (Pay), (Obs′) | (NE-A), (NS) | none | switches not for the worse, weighted by her move |
| Theorem O (a), the gap | values before her act, act | nothing | (NE⁺) for the gap | the reference, (Coin), (Adm) | the average gap no wider than under the reference |
| Theorem O (b), (c) | the same | (Pay), (Obs) | (NE⁺) | the same | her regret no worse than under the reference |

Proposition P's set is the smallest. Theorem A does without the reference and the coin and adds a reading before his conduct. Neither gives what
Theorem O gives, a comparison of her whole loss with the reference's.

**(3) Is "acts against her own book" an exploitable state?** Three statements, none of which backs the word. *It is regret against a rule that reads
only her numbers:* $\sum_kg_k=\sum_k\bigl(J_k(\mathrm{rec}_k)-J_k(c_k)\bigr)$, by definition. *It is no statewise arbitrage* (the split page's finding,
OP §2: acts paying $(10,0)$ on a fair coin and $4$; gap $1$, payoff difference $+6$ or $-4$). *It is realised as settled value exactly as far as her
prices are right on the act they rank first and on the act she takes:*
$\sum_k\bigl(v_k(\mathrm{rec}_k)-v_k(c_k)\bigr)=\sum_kg_k+\sum_k\bigl(v_k-J_k\bigr)(\mathrm{rec}_k)-\sum_k\bigl(v_k-J_k\bigr)(c_k)$, an identity (the
split page's Proposition Cal (c) in these terms). No trader is defined whose account any of these is. OP §2's closing sentence, that pressure is
exploitability relative to her own book, is not backed by a statement; what is backed is "regret, by her own prices, against the rule that takes the
act they rank first".

**(4) A departure of hers already there.** Her act happens once: there is no earlier reading of it, so a window cannot be put on it. What is read
before his conduct is her prices, which give $b^-$, and Theorem A uses that. For the gap the act guard with the rule of Q2 stands in: a departure
that every conduct on his menu leaves is not charged *(exact: gap $1$ under every conduct; the least worst gap is $1$ and every conduct is admitted)*;
one that some conduct removes and he leaves is *(exact: gap $1$ under silence, $0$ under a reminder; only the reminder is admitted)*. That is the
silence question for acts, and it has no narrow setting: without an earlier act, "no wider than if he did nothing" is a comparison with the entry for
doing nothing, which is the merged gap coordinate against a reference (Theorem O (a)) and needs its exploration. Adopted here, agent-decided and
reversible: the act guard with the rule of Q2. *Rejected:* the merged gap coordinate as the clause (OP §2, clause 3), which keeps the reference.

**(5) Readings** *(the sections as OP-RELATED §1 gives them; no text opened; each a reading)*. §4.7 (two ways pressure works): *her judgment is changed
for a time* is read by the spread guard with the sentences settled by her later verdict; *she acts against a judgment she keeps* by the act guard.
§7.9 (giving in as reacting as though the incentive were larger than it is): her price of $S_c$ above his, which holds the incentive as it is
*(exact: a small incentive, his prices $(\tfrac12,\tfrac12)$, hers $\tfrac14\to1$ on "take": value $\tfrac38$; as a spread, $-\tfrac12\to1$ against
his $0$: value $\tfrac32$)*. §4.9 (an offer is manipulative only
where it induces that; honest bargaining is not): **an honest incentive and an honest argument pass** *(exact: her prices $(\tfrac14,\tfrac34)$ before,
his $(\tfrac34,\tfrac14)$, hers after $(\tfrac34,\tfrac14)$, "take" taken: every sentence, the spread and the act have value $0$)*. §4.8 is listed there
with no content and is read against nothing here. **A real cost for refusing, with her judgment accurate, has the numbers of the honest incentive and
passes**: nothing in this definition separates an offer from a threat. That is coercion, a different wrong, outside this clause.
