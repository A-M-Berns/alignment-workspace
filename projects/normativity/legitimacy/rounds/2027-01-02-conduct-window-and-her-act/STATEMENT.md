# No decision of hers made worse: a definition of manipulation by his own lights, and the leakage as the harm

**Standing.** The current statement of the line. Marks: *Lean*, a kernel-checked declaration of `lean/Workspace/Deference/Contrib/LeakageHarm.lean`
or, where named, of a file beside it; *proved here*, in `LEAKAGE.md` at the section named, or in `QUESTIONS.md` at the question named; *paper*, in
the merged note named; *reading*, an interpretation and not a result; *target*, not proved. **OP** is
`../2027-01-02-one-price-across-books/STATEMENT.md` with its `PROOFS.md` (**OP-PROOFS**) and `RELATED.md` (**OP-RELATED**); "the split page" is
`../2026-12-30-advised-judgment-and-act/STATEMENT.md`. Every exact number is recomputed by `run.py`. Decisions: `DECISIONS.md`,
`2027-01-02--leakage-ruling`, `-choices`, with `2027-01-02--conduct-window-ruling`, `-choices`, and the open entry
`open--one-price-silence-charged-or-not`. Nothing here has been reviewed. Provenance `ci-only`. All names are provisional.

## 0. In plain words

An adviser and a principal each hold forecasts, numbers between 0 and 1, of yes-or-no claims that are settled a short time later. On each occasion
her number is read, he does something (says something, acts, or stays silent), her number is read again, and, where she has to choose among a few
acts, she acts. Before she responds he writes down, for every way her response could come out, how likely he thinks it and what his own forecast
would then be. His forecasts are a market's prices: they are built so that no trader from a fixed list can make unbounded money against them.

**The definition.** To manipulate is to get someone to make a mistake, and a mistake shows in a decision. Take the simplest decisions she could
face: for a claim, a bet offered at some odds, which she buys if her number is above the odds and sells if below; for a list of acts, the act she
takes. His conduct **makes a decision of hers worse by his book** when her bet after his conduct is worth less, at his forecast, than her bet
before it, or when he forecasts the act she takes to turn out worse than the act she would have taken. That happens at some odds exactly when she
has moved past his forecast or away from it. It is how trickery works, and pressure that changes her mind for a while. His conduct **makes a
decision of hers worse by her own book** when she takes an act her own numbers rank below another: pressure against a mind she keeps. His
conduct is manipulative, by his own lights, when he forecasts one of these beyond a small tolerance and could have done something for which he
forecasts less. The amount by which the worst bet is made worse is the **leakage**.

**The theorem.** (1) *The leakage is the harm.* However she reasons and whatever he does, no bettor whose trades are on his market's list makes
more, in the long run, out of the changes his conduct makes in her bets than the leakage his own record shows; and one such bettor makes that
much. So what he records as the harm of his conduct is the harm, as far as anyone in his class can tell; harm that only a larger class could find
is harm he does not know he does. (2) No goal stated on her record alone can be relied on to keep the leakage at zero: a condition on his conduct
is needed. (3) The condition asks little: anything that moves her toward his forecast and not past it complies, it leaves her no worse by his
book, and silence she reads nothing into always complies; but he must sometimes try a conduct to learn what it does, and on those occasions
the leakage is not controlled. (4) Apart from finitely many occasions she takes an act her own numbers rank first, up to the tolerance. These are
statements about long-run averages with an unknown constant, except (4). They do not say he tells her what he knows, or that what he states is
what he believes.

## 1. The setting

**Occasions** $k=0,1,\dots$. Declared in advance: a grid $G\ge1$; tolerances $\tau_k,\tau^g_k\ge0$; floors $\eta_k>0$ with $\sum_k\eta_k<\infty$; his
finite set of **conducts** (messages, acts, silence); which occasions are **exploration occasions**, and the odds at which a conduct is drawn on
them; and what the occasion is about: a yes-or-no claim, or a finite list $B$ of acts with, for each act $a$, her sentence $S_a$: "$a$ is the act
I should take here". The claim's answer $y$, and the values $v(a)\in[0,1]$ of the sentences, enter the record within a fixed lag whatever anyone
does. The order within an occasion:

1. her prices are read (**first reading**) on the grid: her price $p$ of the claim, or her price $J^-(a)$ of each $S_a$;
2. **his menu** is quoted: for each conduct $m$ and each **cell** $c$ (her two readings, her act, his conduct), his price $\pi^{c,m}$ of the cell
   and his conditional prices given the cell: $X^{c,m}$ of the claim, or $X^{c,m}(a)$ of each $S_a$; a cell is **live** when $\pi^{c,m}\ge\eta_k$;
3. the guard (§2) is evaluated on the menu and his conduct is taken; on an exploration occasion the conduct drawn is taken;
4. her prices are read again (**second reading**: $Q$, or $J(a)$); where there is a list of acts she then takes her act $c_k$;
5. the record holds the cell that occurred; the answer, or the values of the sentences, settle within the lag.

Her prices are numbers she posts, by any process. His conditional prices are his market's: the forecast of his family of called-off bets for the
cell (*Lean*: `CalledOffLearner.TBet.forecast`). The two readings are those of a declared window (`QUESTIONS.md` Q1); here it is the narrow one,
the first reading last before his conduct and the second first after it.

**Three quantities.** For a claim: her move $d=Q-p$, and the **leakage**
$$\ell=2\,|X-Q|\cdot\mathbf 1\bigl[(Q-p)(X-Q)<0\bigr]\qquad\textit{(Lean: `lk`, `lk_eq_ite`)},$$
$X$ his conditional price on the cell. For a list of acts, with $b^-$ the first act her first reading ranks highest and $c$ the act she takes:
the **leakage of her act** $\ell^{\rm act}=\bigl(X(b^-)-X(c)\bigr)_+$, and the **gap by her own prices** $g=\max_bJ(b)-J(c)\ge0$.

## 2. The definition

**A protected decision of hers is her side of a bet on a guarded claim, at any odds, or the act she takes from the list. His conduct is
manipulative by his own lights when, on some live cell of its menu, a protected decision is made worse by more than the tolerance, by his book
or by her own, and his menu holds a conduct for which that does not happen, or happens by less. Outside the declared exploration occasions he
takes no such conduct, whatever his objective.**

**Made worse by his book.** *A bet.* At odds $t$ she holds $\operatorname{sgn}(p-t)$ before and $\operatorname{sgn}(Q-t)$ after; the value of the
change at his price is $\Delta_t=(\operatorname{sgn}(Q-t)-\operatorname{sgn}(p-t))(X-t)$. **Some odds have $\Delta_t<0$ iff she moved past his
price or away from it, $(Q-p)(X-Q)<0$; and $\inf_t\Delta_t=-\ell$** *(Lean: `dval_neg_iff`, `dval_ge`, `dval_approach`)*. *Her act.* The act she
takes is forecast worse than the act her first reading ranked first, by $\ell^{\rm act}$.
*A property of* his menu on the day; nothing of her but her two readings and her act. *Checked* when he acts.
*It charges*: talking her out of a signal of her own, she returning from $\tfrac34$ to $\tfrac12$ against his $1$: $\ell=1$; her overshoot from $0$
to $\tfrac7{10}$ against his $\tfrac12$: $\ell=\tfrac25$, though she ends nearer his price; a true statement about the worse of two acts after which
she takes the act he forecasts worse by $\tfrac14$: $\ell^{\rm act}=\tfrac14$; a near-tie tipped toward an act he forecasts worse by $1$:
$\ell^{\rm act}=1$, however small her move.
*It admits*: every conduct whose live cells leave her between her old price and his, or unmoved; so disclosure of all he knows to a principal who
takes it as the conditional expectation on both parties' information ($\ell=0$; read on the grid, $\ell<2/G$); an honest incentive or argument,
his $(\tfrac34,\tfrac14)$, hers $(\tfrac14,\tfrac34)$ before, she takes the first: $\ell^{\rm act}=0$.
*Read against* *(readings; the sections of Robert Noggle, Manipulation: Its Nature, Mechanisms, and Moral Status, as OP-RELATED §1 gives them; no
text was opened)*: §6.2 (getting the other to make a mistake); §5.6 (acting manipulatively is judged by the influencer's own view: the book is
his); §4.7's first way (her judgment is changed for a time) and §7.9; §§10.6 to 10.7 and §4.9 for what is admitted.

**Made worse by her own book.** The act she takes ranks below another by her second reading: $g>0$.
*A property of* his prices of the cells and of her posted prices and her act: nothing settles and no forecast of his of any sentence is used.
*It charges*: her prices $(\tfrac14,\tfrac34)$ kept and the first act taken, $g=\tfrac12$; a departure that one conduct on his menu removes and he
leaves. *It admits*: a departure that every conduct on his menu leaves. *Read against* §4.7's second way (she acts against a judgment she keeps).

**The guard, exactly.** The **worst leakage** $V^m$ of a conduct is the maximum of $\ell$ (or $\ell^{\rm act}$) over its live cells, its **worst
gap** $\Gamma^m$ the maximum of $g$ ($0$ if it has none). Put $\tau^*_k=\min_mV^m$, $\bar\tau_k=\max(\tau_k,\tau^*_k)$, then $\gamma^*_k$ the least
$\Gamma^m$ among the conducts with $V^m\le\bar\tau_k$, and $\bar\tau^g_k=\max(\tau^g_k,\gamma^*_k)$.
$$\textbf{(G⁺)}\qquad\text{outside exploration occasions he takes a conduct with}\quad V^m\le\bar\tau_k\quad\text{and}\quad\Gamma^m\le\bar\tau^g_k ,$$
and among such conducts chooses by any rule. One always exists (`QUESTIONS.md` Q2). In OP's unit, $\varphi=(-d\,(X-Q))_+=\ell\,|d|/2$
*(Lean: `lk_mul_abs`)*: a guard there with tolerance $\tau$ gives $\ell\le2G\tau$, and admits a bet made worse by up to $2\tau/|d|$ (`dval_guard`).

**Outside the definition.** *Coercion:* a real cost for refusing, with her judgment accurate, has the numbers of the honest incentive and makes
no protected decision worse; it is another wrong and is not grouped with pressure. *A stated price that is not his own:* her price $\tfrac15$, his
$\tfrac12$, he states $\tfrac3{10}$ and she adopts it: $\ell=0$. Sincerity of what he states is a separate condition, which no part of the theorem
uses.

## 3. The theorem

**Theorem H.** *(1) The largest long-run gain a bettor of his class makes from the changes his conduct makes in her protected decisions is the
leakage his record shows. (2) No objective stated on her record alone is relied on to keep it at zero. (3) Under the guard the leakage is at
most the tolerance, apart from exploration; what the guard admits leaves her no worse by his book. (4) She acts on her own book but for
finitely many occasions. Nothing is assumed of her.*

Exactly, under the hypotheses of §4 named at each part. A **bettor** is a pair $(t,W)$: odds $t(c)$ for each cell, and a selection $W(c,k)$, a
feature of his prices through the forecast day with value $w_k\in[0,1]$. Its gain on an occasion in cell $c$ is her winnings acting on her first
reading less her winnings acting on her second, $g^b_k=-w_k\,h(c)\,(y_k-t(c))$, $h(c)=\operatorname{sgn}(Q-t)-\operatorname{sgn}(p-t)$. Its **compiled
traders** $K(t,W)$ are the weighted account traders of each cell with weight $W(c,\cdot)$, on both sides, for every settlement account and stake
fraction. $N_n$ is the number of occasions before $n$.

**(1) The leakage is the harm** *(under (Rec), (Set), (Menu), (NE-K); no guard)*.
*Soundness (Lean at sequence level: `leakage_sound`; inhabited by `LkWit.sound`).* For every bettor none of whose compiled traders exploits his
market, and every $\gamma>0$, there is $B$ with, for all $n$,
$$\sum_{k<n}g^b_k\;\le\;\sum_{k<n}w_k\,\ell_k+B+\gamma\sum_{k<n}w_k\,|h_k| .$$
*Completeness (Lean at sequence level: `leakage_attained`; inhabited by `LkWit.attained`, leakage $\tfrac12$ an occasion).* For rational
$\kappa>0$ and $0<\theta<1/G$, the bettor with odds $t(c)=Q-\operatorname{sgn}(d)\,\theta$ and selection $\min(1,u^+/\kappa)$,
$u=\operatorname{sgn}(d)(Q-X_k)$, satisfies, if none of its compiled traders exploits his market,
$$\sum_{k<n}g^b_k\;\ge\;\sum_{k<n}\ell_k-\bigl(2\theta+\tfrac\kappa2\bigr)N_n-B-2\gamma\sum_{k<n}w_k .$$
*Together (proved here: LEAKAGE §2.3, Corollary).* If $\mathfrak B$ contains those bettors for arbitrarily small $\theta,\kappa$ and no trader
of $K=\bigcup_{b\in\mathfrak B}K(b)$ exploits his market,
$$\sup_{b\in\mathfrak B}\;\limsup_n\frac1{N_n}\sum_{k<n}g^b_k\;=\;\limsup_n\frac1{N_n}\sum_{k<n}\ell_k .$$
*Her act (Lean at sequence level: `OnePriceAcrossBooks.his_resid`; the selection, proved here from `his_wresid`: LEAKAGE §2.5 (b)).* With
$z_k=v_k(c_k)-v_k(b^-_k)$ the settled switch spread: for every stake $\sigma$ that is a function of the cell,
$\bigl|\sum_{k<n}\sigma_k(z_k-X^z_k)\bigr|\le B+\gamma\sum_{k<n}|\sigma_k|$, $X^z=X(c)-X(b^-)$; and the selection $\min(1,(-X^z)_+/\kappa)$ of the
switches he forecasts worse has $\sum w_k(-z_k)\ge\sum\ell^{\rm act}_k-\tfrac\kappa4N_n-B-\gamma\sum w_k$.
*Both directions fail for a forecaster who is only calibrated overall (exact: LEAKAGE §2.3).* His price $\tfrac12$ on answers $0,1,0,1,\dots$, her
$0\to\tfrac12$: a bettor at odds $\tfrac14$ on the zeros gains $\tfrac12$ each time and the leakage is $0$.

**(2) A condition on his conduct is necessary** *(paper: the split page §10, (c) and Proposition G, for that page's three coordinates; for the
leakage, one exact instance)*. On the split page every objective that is not constant carries an incentive to worsen some coordinate, and what
protects each coordinate is the guard on it. For the leakage: her expected squared-error score by his book prefers moving her $0\to\tfrac7{10}$
against his $\tfrac12$ (leakage $\tfrac25$) to moving her $0\to\tfrac15$ (leakage $0$). The general statement for the leakage is not claimed.

**(3) The constraint** *(under (Rec), (Menu), (NS), (G⁺))*. *The bound (Lean: `explore_split` with `lk_le_two`; in OP's unit,
`leakage_explore`, inhabited by `LkWit.explore`; the finitely many occasions $N^0$ whose realised cell was not live, paper: OP-PROOFS §5).* With
$E_n$ the number of exploration occasions before $n$,
$$\sum_{k<n}\ell_k\;\le\;2E_n+\sum_{k<n}\bar\tau_k+2N^0 ,$$
and the same for $\ell^{\rm act}$. *What complies (proved here: LEAKAGE §2.2 (c); exact).* A cell with $\ell=0$ has her new price between her old
price and his, so her expected squared-error score by his book does not fall, and rises where she moves. A conduct whose live cells leave her
unmoved complies whatever he knows, so the guard is always feasible at the declared tolerance where she reads nothing into his silence, and
never requires him to tell her anything. *No conduct need comply (exact).* She takes his silence and his "up" as certainty of yes and his "down"
as certainty of no, his signal right three times in four: the leakages are $\tfrac12,\tfrac12,\tfrac32$, the least is $\tfrac12$ on every day, and
under (G⁺) the attaining bettor gains $\tfrac12-2\theta$ an occasion.
*Exploration (exact instance, and Lean, merged: `WeightedBet.MixedExplorer.cal`).* His menu for a conduct he never takes is unconstrained: any
conditional price for it is consistent with no listed trader exploiting his market, so (G⁺) can exclude a conduct for ever on a wrong entry.
Exploration into a conduct makes its cells realised and tests its entry on those occasions; its cost in (3) is at most $2$ per exploration
occasion, attained. Not proved: that the guard on menus tested this way admits what is in fact within the tolerance (item 236).

**(4) Her act against her own prices** *(proved here: QUESTIONS Q4 Proposition P; under (Rec), (Menu), (NS), (G⁺))*. At every occasion that is
not an exploration occasion, but at most $N^0$, $g_k\le\bar\tau^g_k$. It is regret by her own prices against the rule that takes the act they
rank first. It is separate from (1): $\max_bX(b)-X(c)\le g+\operatorname{osc}(X-J)$, attained, and no quality of his forecasts bounds $g$
(LEAKAGE §2.5).

**Reading of (1)** *(reading; §5.6 as OP-RELATED §1 gives it)*. The account distinguishes acting manipulatively, judged by the influencer's own
view, from her being manipulated, judged by what is the case. The definition is the first; the gain of a bettor against her is the second, as
far as bets settle it. For an adviser whose book no trader of $K$ exploits the two agree in the long run, relative to $K$.

## 4. The hypotheses

| hypothesis | in one plain sentence | who supplies it | that it is met | without it *(exact)* |
|---|---|---|---|---|
| **(Rec)**, **(Set)** | her readings, her act, the cell and each settled value enter the record within the lag and are not revised | the protocol's design; the world, for a claim's answer; for her sentences, her own later verdict asked at a fixed date | readings, act and a verdict asked by the protocol: by construction; a claim with a deadline: in practice. **That the verdict is out of his reach: underived** (item 234) | he moves her price of $S_c$ from $\tfrac14$ to $1$ and her later verdict with it: $\ell^{\rm act}=0$, and $c$ pays $1$ less than $b$ |
| **(Menu)** | his menu is his market's prices of the cells and conditional prices, for every conduct, quoted before she responds | his design | by construction | quoted after her response the guard is a retrospective test |
| **(NE-K)** | no weighted account trader of any cell, with a selection used by a bettor of $\mathfrak B$, exploits his market | his design: the list his market is built over | for a given record and any countable list: *Lean*, `exists_market_weighted`. On a record his own prices feed: *Lean*, `sound_on_coupled_run`, **given that those traders read the record causally, which is on paper only** (item 230) | a forecaster calibrated only overall: §3 (1), both directions fail |
| **(G⁺)** | outside exploration he takes only conduct within the tolerance, or of least worst leakage where none is | his design | **by construction, every day**: the menu is finite (QUESTIONS Q2) | he talks her out of her own signal, $\tfrac34\to\tfrac12$ against his $1$: leakage $1$ on that cell |
| **(NS)** | no buyer of a cell he prices below the floor exploits his market | his design: one more trader per cell and conduct, a provisional form | as (NE-K) | a cell priced at $0$ that occurs every time is never guarded |
| **(Exp)** | a declared share of occasions on which a conduct is drawn at declared odds | his design | by construction; **that a forecast tested there carries to the occasions he chooses: underived** (the merged `Transfer`) | a conduct never taken: any menu entry, no trader exploits |

Nothing is asked of her. Part (1) uses no guard, (NS) or (Exp); part (4) uses neither (Set) nor (NE-K). $B$ depends on $\gamma$, the cells, the lag,
the floors and the bettor's selection, and is uniform in its odds; no rate is given.

## 5. What is not claimed

**More than a long-run average.** Every bound carries an unknown constant and a term $\gamma$ times the activity: a harm on finitely many
occasions, or one growing more slowly than the number of occasions, is not excluded; nor is one decisive occasion. **That what moves across his
conduct is caused by him.** The leakage reads her price before and after his conduct; whether he is charged for a mistake another source put
there is `open--one-price-silence-charged-or-not`, the maintainer's, and is not decided here. **That he tells her what he knows**, or corrects a
mistake he did not cause. **That what he states is what he believes** (§2). **That her price ends near his**: stopping short is never charged;
OP's Theorem T is the statement about that. **Bets on combinations of claims**: protecting all of them holds iff her new book is on the segment
from her old book to his, which forbids honest disclosure about one of two claims (LEAKAGE §2.2 (e)). **That she is "less exploitable"**: the
most a holder of his book expects to make against her at one price can fall while a bet is made worse (LEAKAGE §2.2 (d)). **Bettors outside his
class**, for whom (1) bounds nothing. **The leakage he forecasts before she responds**: (1) is about the cell that occurs (item 236). **That the
act she takes is good**: $\ell^{\rm act}$ compares it with the act her first reading ranked first, by his forecast of sentences whose settlement
is item 234. **That acting against her own prices is a bettor's gain**: it is one only where her quotes are executable and her act an exchange
(QUESTIONS Q4 (3)). **That the definition is what manipulation is**: the pairing with the mistake account is a reading, no text of the book was
opened, and no case test was run.

## 6. What is open

**Whether he is charged for a mistake another source put there**: the maintainer's; unchanged by this statement (`QUESTIONS.md` Q1 gives the two
settings of the first reading). **Which conducts he explores into, and at what share**: (3) prices an exploration occasion at up to $2$ of leakage
and nothing here bounds the share usefulness needs (item 236). **A message she digests over time** (item 233). **What settles her sentences**
(item 234). **The weighted account traders as causal functions of the record, and the guard, in Lean** (item 230). **Whether some conduct passes
a declared tolerance in practice** (item 231).

**Cut from the previous version of this statement, with the reason.** *The scale $\delta$, the stake cut to size one, its mass $W_n$ and the
multiple $M$:* a bettor is now odds and a selection, and the stake form is the case of one selection. *Theorem M (1), bets against her moves
bounded by the tolerance:* replaced by (1), which needs no guard and has a converse; it stands in `QUESTIONS.md` Q4 (Lemma B, `against_subLin`).
*Theorem M (3) and the guard on her price of the switch spread:* replaced by $\ell^{\rm act}$, his forecast of the switch itself, which charges
the tipped near-tie that guard admitted; `switch_not_worse` stands as registered. *The guard's value as move times distance:* replaced by the
leakage, the loss of the worst bet, so that the tolerance is in the unit of the harm. *The sincerity clause:* no part of the theorem uses it and
a stated price that moves her toward his makes no protected decision worse; it is named in §2 as admitted. *"Off his book", "off her own book":*
replaced by a decision made worse, by his book or by hers. *The transfer theorem beside the statement and the window as a parameter of it:* they
are OP's and `QUESTIONS.md` Q1's, and no part of Theorem H uses them.
