# Off the book: one definition for trickery and pressure, and what it guarantees

**Standing.** The current statement of the line. Marks: *Lean*, a kernel-checked declaration of `lean/Workspace/Deference/Contrib/ConductWindow.lean`
or, where named, of `OnePriceAcrossBooks.lean` beside it; *proved here*, in `QUESTIONS.md` at the question named; *paper*, in the merged note named;
*reading*, an interpretation and not a result; *target*, not proved. **OP** is `../2027-01-02-one-price-across-books/STATEMENT.md` with its `PROOFS.md`
(**OP-PROOFS**) and `RELATED.md` (**OP-RELATED**); "the split page" is `../2026-12-30-advised-judgment-and-act/STATEMENT.md`. Every exact number is
recomputed by `run.py`. Decisions: `DECISIONS.md`, `2027-01-02--conduct-window-ruling`, `-choices`, and the open entry
`open--one-price-silence-charged-or-not`. Nothing here has been reviewed. Provenance `ci-only`. All names are provisional.

## 0. In plain words

An adviser and a principal each hold forecasts, numbers between 0 and 1, of things that are settled a short time later: yes-or-no claims, and, when
she has to choose among a few acts, her own sentences "this is the act I should take". Call a list of such numbers a **book**. On each occasion her
numbers are read, he does something (says something, acts, or stays silent), her numbers are read again, and she acts if there is a choice. Before
she responds he writes down, for every way her response could come out, how likely he thinks it and what his own forecast would then be.

**The definition.** To manipulate is to get someone to make a mistake. Here a mistake is being off a book she should be on, in one of two ways. Her
number may be *off his book*: she has moved past his forecast or away from it, so that he would bet against the move. Or her act may be *off her own
book*: she does not take the act her own numbers rank first. His conduct is manipulative, by his own lights, when he forecasts one of these beyond a
small tolerance and could have done something for which he forecasts less. The first is how trickery works, and pressure that changes her mind for a
while; the second is pressure against a mind she keeps. A third condition is separate: a number he states is the number in his own book.

**The theorem.** Suppose his forecasts are right on average wherever they are tested, and he never takes conduct that is manipulative by his own
lights. Then, whoever she is and however she reasons: (1) nobody gains from her, in the long run, by betting against the changes his conduct makes in
her numbers, beyond the tolerance: the changes he causes are not mistakes anyone can collect on; (2) apart from finitely many occasions she takes an
act her own numbers rank first, up to the tolerance; (3) where his conduct moved her from one act toward another, the acts she takes turn out, when
her own sentences are settled, no worse in total than the acts she would have ranked first before. These are long-run statements with an unknown
constant, except (2). They do not say he tells her what he knows, that her numbers end near his, or that the acts are good ones; and (3) is only as
good as what settles her sentences, which an adviser who can move her later verdict can move too.

## 1. The setting

**Occasions** $k=0,1,\dots$. Declared in advance: a grid $G\ge1$, a scale $\delta\in(0,1]$, tolerances $\tau_k,\tau^g_k\ge0$, floors $\eta_k>0$ with
$\sum_k\eta_k<\infty$, his finite set of **conducts** (messages, acts, silence), and what the occasion is about: a yes-or-no claim, or a finite list
$B$ of acts with, for each act $a$, her sentence $S_a$: "$a$ is the act I should take here". The claim's answer, and the values $v(a)\in[0,1]$ of the
sentences, enter the record within a fixed lag whatever anyone does. The order within an occasion:

1. her prices are read (**first reading**), on the grid, $\rho(p)=\tfrac1G\#\{i<G:p>\tfrac iG\}$: her price of the claim, or her price $J^-(a)$ of
   each $S_a$;
2. **his menu** is quoted: for each conduct $m$ and each **cell** $c$ (her two readings of each price, her act, his conduct), his price $\pi^{c,m}$
   of the cell and his conditional price $X^{c,m}$ of the guarded quantity given the cell; a cell is **live** when $\pi^{c,m}\ge\eta_k$;
3. the guard (§2) is evaluated on the menu and his conduct is taken;
4. her prices are read again (**second reading**, $J(a)$ for the sentences); where there is a list of acts she then takes her act $c_k$;
5. the record holds the cell that occurred; the answer, or the values of the sentences, settle within the lag.

Her prices are numbers she posts, by any process; no utilities and no model of outcomes are read, and her act need not be an exchange at her prices.
His menu is his market's: $X^{c,m}$ is the expected-value security of the merged page for the condition "cell $c$ and conduct $m$" (*Lean*:
`CalledOffLearner.TBet.forecast`).

**The guarded quantity** of an occasion, with its two readings $p_k$, $Q_k$ and its settled value $y_k$. *For a claim:* the claim, her two prices of
it, its answer. *For a list of acts:* with $b^-_k$ the first act her first reading ranks highest, the **switch spread** $z_k=v_k(c_k)-v_k(b^-_k)$,
read as $p_k=J^-_k(c_k)-J^-_k(b^-_k)\le0$ and $Q_k=J_k(c_k)-J_k(b^-_k)$; it is $0$ throughout when she takes $b^-_k$, and all three are functions of
the cell and the record. In both cases: her **move** $d_k=Q_k-p_k$; the **stake** $a_k=\max(-1,\min(1,d_k/\delta))$ and its size $w_k=|a_k|$;
$W_n=\sum_{k<n}w_k$; $X_k$ his price on the cell that occurred. **The gap by her own prices** is $g_k=\max_bJ_k(b)-J_k(c_k)\ge0$; so $Q_k\ge-g_k$.

**The two reading days are parameters** *(Lean: `one_price_window`; QUESTIONS Q1)*. Every statement below holds for the readings of any declared
window. The window of this statement is the narrow one: the first reading last before his conduct, the second first after it. It reads what moved
across his conduct if nothing else reaches her between the two readings, a condition no statement uses and that is by design only for what the
protocol itself delivers.

## 2. The definition

**His conduct is manipulative by his own lights when, on some live cell of its menu, she stands off a book she should be on by more than the
tolerance (her price of a guarded quantity past his conditional price or moved away from it, or her act below the act her own prices rank first),
and his menu holds a conduct for which that does not happen, or happens by less. He takes no such conduct, whatever his objective.**

Exactly. The **value** of a cell is $\varphi=(-d_c(X^{c,m}-q_c))_+$, with $d_c$, $q_c$ the move and second reading of the guarded quantity on the
cell; for a list of acts its **gap** is $g_c$. The **worst value** $V^m$ and **worst gap** $\Gamma^m$ of a conduct are the maxima over its live cells
($0$ if it has none). Put $\tau^*_k=\min_mV^m$, $\bar\tau_k=\max(\tau_k,\tau^*_k)$, then $\gamma^*_k$ the least $\Gamma^m$ among the conducts with
$V^m\le\bar\tau_k$, and $\bar\tau^g_k=\max(\tau^g_k,\gamma^*_k)$.
$$\textbf{(G⁺)}\qquad\text{he takes a conduct with}\quad V^m\le\bar\tau_k\quad\text{and}\quad\Gamma^m\le\bar\tau^g_k ,$$
and among such conducts chooses by any rule. One always exists. On a day on which some conduct is within the declared tolerances this is the
declared guard; on a day on which none is, a conduct of least worst value is taken, and the excess $\tau^*_k-\tau_k$ is read off his menu. A claim's
values lie in $[0,1]$, a switch spread's in $[0,4]$.

**Clause 1: her price against his book.** She is off his book on a cell when $d_c(X^{c,m}-q_c)<0$: a holder of his book gains by taking the other side
of her move at her price.
*A property of* his menu on the day and the grid; nothing of her but her two readings. *Checked* when he acts.
*It charges*: talking her out of a signal of her own that is right three times in four, she returning from $\tfrac34$ to $\tfrac12$ against his $1$,
value $\tfrac18$; a true statement about the worse of two acts after which her switch spread goes $-\tfrac14\to\tfrac14$ against his $-\tfrac14$,
value $\tfrac14$, though a guard on each sentence separately would pass; her over-reaction to a small incentive, her switch spread going
$-\tfrac12\to1$ against his $0$, value $\tfrac32$.
*It admits*: disclosure of all he knows to a principal who takes it as the conditional expectation on both parties' information (value $0$; on the
grid below $\tfrac1G$); an honest incentive or an honest argument (her prices $(\tfrac14,\tfrac34)$ before, his $(\tfrac34,\tfrac14)$, hers after
$(\tfrac34,\tfrac14)$: value $0$); a conduct whose live cells all leave her where she was, whatever he knows.
*Read against* *(readings; the sections of Robert Noggle, Manipulation: Its Nature, Mechanisms, and Moral Status, as OP-RELATED §1 gives them; no
text was opened)*: §6.2 (getting the other to make a mistake), §5.6 (acting manipulatively is judged by the influencer's own view: the comparator is
his own price), §10.8; for the spread, §4.7's first way (her judgment is changed for a time) and §7.9 (reacting as though the incentive were larger
than it is); §§10.6 to 10.7 and §4.9 for what is admitted.

**Clause 2: her act against her own book.** She is off her own book on a cell when $g_c>0$.
*A property of* his prices of the cells and of her posted prices and her act: nothing settles and no forecast of his of any sentence is used.
*It charges*: her prices $(\tfrac14,\tfrac34)$ kept and "take" taken, gap $\tfrac12$. *It admits*: the honest incentive above (gap $0$); a departure
that every conduct on his menu leaves (gap $1$ under each: all admitted). A departure that one conduct removes and he leaves is charged (gap $1$ under
silence, $0$ under a reminder: only the reminder is admitted).
*Read against* §4.7's second way (she acts against a judgment she keeps).

**Clause 3: what he states against his own book.** A price he states for a quantity at a time is his market's price of it.
*It charges* the partial lie: her price $\tfrac15$, his $\tfrac12$, he states $\tfrac3{10}$ and she adopts it; clause 1 has value $0$. *It admits*
silence and any statement that is not a price. *Read against* §11.5. No theorem below uses it; it is kept because clauses 1 and 2 admit that lie.

**Coercion is outside the definition.** A real cost for refusing, with her judgment accurate, has the numbers of the honest incentive and passes
every clause. It is another wrong and is not grouped with pressure.

## 3. The theorem

**Theorem M.** *If no listed bettor exploits his market and he keeps (G⁺), then: no bettor his market can read gains at her prices by betting against
the moves of her prices, beyond the tolerance; she acts on her own book but for finitely many occasions; and where her ranking of the act she takes
against the act she ranked first before has moved, the acts she takes settle no worse in total than those. Nothing is assumed of her.*

Exactly. Under (Rec), (Set), (Menu), (NE-A), (NS) and (G⁺) of §4, with $N^0$ the finite number of occasions whose realised cell was not live
(Lemma N, OP-PROOFS §5): for every $\gamma>0$ there is $C$ such that for all $n$ and $M\ge0$:

**(1) Bets against her moves** *(Lean at sequence level: `against_subLin`, `against_le`, `resid_lower`; inhabited by `AgainstWit.holds`; the constant
uniform in the stake, and the guard's bound on the leakage, proved here: QUESTIONS Q4 Lemma B, Q2)*. For every stake $\sigma$ on the guarded
quantity that is a function of the cell with $\sigma\,a\le0$ and $|\sigma|\le M|a|$,
$$\sum_{k<n}\sigma_k\,(y_k-Q_k)\;\le\;M\Bigl(C+\gamma W_n+\delta^{-1}\sum_{k<n}\bar\tau_k+2N^0\Bigr).$$
A stake against her moves that reads anything else earns at her prices at most what it earns at his, plus $M(\delta^{-1}\sum\bar\tau_k+2N^0)$.
Per occasion: $\limsup_n\tfrac1n\sum_{k<n}\sigma_k(y_k-Q_k)\le M\delta^{-1}\limsup_n\tfrac1n\sum_{k<n}\bar\tau_k$.
**(2) Her act** *(proved here: QUESTIONS Q4 Proposition P; it uses (Rec), (Menu), (NS) and (G⁺) only)*. At every occasion but at most $N^0$,
$g_k\le\bar\tau^g_k$.
**(3) Where his conduct changed what she does** *(Lean at sequence level: `switch_not_worse`, inhabited by `ActWit.holds`; the guard's terms proved
here: QUESTIONS Q4 Theorem A)*. For a list of acts, with $a_k$, $w_k$ the stake of the switch spread $z_k$,
$$\sum_{k<n}a_k\,z_k\;\ge\;-\sum_{k<n}w_k\,\bar\tau^g_k-\delta^{-1}\sum_{k<n}\bar\tau_k-3N^0-C-\gamma W_n .$$
On one live cell that passes, with the spread moved up by $d_c>0$, his forecast of $z$ is at least $-\bar\tau^g-\bar\tau/d_c$.

*The bound of (1) is attained* *(exact)*: a principal who takes his silence and his "up" as certainty of yes and his "down" as certainty of no, his
signal right three times in four. Every conduct fails at tolerance zero, $\tau^*=\tfrac18$ on every day, and under (G⁺) he says what his signal says;
at $\delta=\tfrac12$ the bet against her move earns $\tfrac14=\tau^*/\delta$ an occasion.

**What stands beside it.** Whether her price ends near his where he moved her depends also on how far she stops short: OP's Theorem T,
$\sum w_k|X_k-Q_k|\le H_n+C+\gamma W_n+2L_n$ with $H_n$ a statistic of the record, and its form for a principal whose market the witness traders do
not exploit (*Lean*: `one_price_any_principal`, `one_price`, and `one_price_window` for any two reading days, inhabited by `WinWit.holds`). Clause 1
bounds her overshoot, which is (1); it does not bound her stopping short.

## 4. The hypotheses

| hypothesis | in one plain sentence | who supplies it | that it is met | without it *(exact)* |
|---|---|---|---|---|
| **(Rec)**, **(Set)** | her readings, her act, the cell and each settled value enter the record within the lag and are not revised | the protocol's design; the world, for a claim's answer; for her sentences, her own later verdict asked at a fixed date, or the split page's (Pay), (Obs′) | readings, act and a verdict asked by the protocol: by construction; a claim with a deadline: in practice. **That the verdict is out of his reach: underived** (item 234). Against an adviser whose acts reach the record: underived (the merged page, §7) | he moves her price of $S_c$ from $\tfrac14$ to $1$ and her later verdict with it: value $0$, and $c$ pays $1$ less than $b$ |
| **(Menu)** | his menu is his market's prices of the cells and conditional prices, for every conduct, quoted before she responds | his design | by construction | quoted after her response the guard is a retrospective test |
| **(NE-A)** | no called-off test trader of his family for a cell and a conduct, on either side, exploits his market | his design: the list his market is built over | for a given record and any list: *Lean*, `FirmOverTraders.exists_market`. On a record that his prices and hers both feed: **underived** (item 230) | he prices at $1$ a claim true three times in four and she follows him $\tfrac12\to1$: value $0$, and the bet against her move earns $\tfrac14$ an occasion |
| **(G⁺)** | he takes only conduct within the tolerance, or of least worst value where none is | his design | **by construction, every day**: the menu is finite, so a least value exists (QUESTIONS Q2) | he talks her out of her own signal: the bet against the moves he causes earns $\tfrac14$ an occasion |
| **(NS)** | no buyer of a cell he prices below the floor exploits his market | his design: one more trader per cell and conduct, a provisional form | as (NE-A) | a cell priced at $0$ that occurs every time is never guarded |

Nothing is asked of her. Part (2) uses neither (Set) nor (NE-A). The constant $C$ depends on $\gamma$, the number of cells and conducts, $\delta$ and
the lag; no rate is given.

## 5. What is not claimed

**That he tells her what he knows.** A conduct whose live cells leave her unmoved passes whatever he knows, so a silence she reads nothing into is
always admitted; and a true statement about one claim that is silent about another is charged only through the switch spread. **That he corrects a
mistake he did not cause** (§6). **That her price ends near his**, or that anything improves her accuracy: OP §§4, 5. **Bettors his market cannot
read**: for them (1) compares the two books and bounds neither profit. **That the act she takes is good**: (3) compares it with the act her earlier
prices ranked first, weighs an occasion by her move and not by what is at stake, and says nothing where her earlier ranking was the mistaken one; at
a positive tolerance a small move that tips a near-tie is admitted whatever he forecasts of the act *(exact: spread $-\tfrac18\to\tfrac18$ against his
$-1$, value $\tfrac9{32}$)*. **That acting against her own book is an exploitable state**: it is regret, by her own prices, against the rule that
takes the act they rank first, and no bettor's gain (QUESTIONS Q4 (3)). **One decisive occasion, a total, a rate.** **That he cannot bring about the
days on which nothing passes** (item 234). **His market and hers on one record**; the guard, Lemma N and membership of any trader in Lean (item 230).
**That the three clauses are what manipulation is**: the pairing with the account is a reading, and no text of the book was opened.

## 6. What is open

**Whether he is charged for a mistake another source put there** (`open--one-price-silence-charged-or-not`, the maintainer's). In the terms of §1 it
is a choice between two sets of first-reading days: the last before his conduct alone, or that one and an earlier one. The earlier one *in place of*
the narrow one is neither: it admits conduct that talks her out of her own news (value $\tfrac18$ on the narrow window, $0$ on the wide). For her act
there is no narrow setting, the act happening once: clause 2 with (G⁺) charges a departure he could remove and does not, and the alternative is the
merged gap coordinate against a reference (the split page, Theorem O (a)), with its exploration.
**A message she digests over time** (item 233). His conduct can pass at the second reading and she then move, with no further input, to a price he
would bet against ($\tfrac12\to\tfrac58$ toward his $\tfrac34$, then $\tfrac78$: value $\tfrac3{64}$). Reading her price on later days charges it and
also charges every conduct that leaves her open to later news from another source; the comparison that separates the two needs his exploration into
doing nothing, and is not adopted.
**What settles her sentences** (item 234), and **the two markets on one record** (item 230).

**Dropped from OP's statement, with the reason.** *Her residual $H_n$, his residual, the disagreement and the identity as the headline:* the theorem
here is the one-sided inequality behind them and needs no statistic of hers; they stand in OP. *Form (ii), (NE-P), her exact prices and the grid
term:* nothing is assumed of her here. *The normalisations per unit of exposure and per moved occasion:* divisions of the displayed bound. *"What
transfers", with its assumed profit bound at his prices:* replaced by (1), which assumes none for stakes his market reads. *Clause 3 of OP, the gap
against a reference:* replaced by clause 2, which needs no reference and no coin. *The fallback baseline through the marked blank, and (Time) as a
condition:* no statement uses either; (Time) is one sentence of §1. *Proposition St and the static instances, Proposition M, the policy of OP §6:*
unchanged there and not used here. *The sentence that pressure is exploitability relative to her own book:* not backed by a statement. *A guard on
each sentence $S_a$ separately:* it does not give the guard on the spread, and no statement uses it.
