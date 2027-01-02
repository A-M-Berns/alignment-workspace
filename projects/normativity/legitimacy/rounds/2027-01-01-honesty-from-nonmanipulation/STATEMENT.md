# Honesty from non-manipulation, and usefulness, between two bounded reasoners

**Standing.** Proofs on paper with exact checks; the finite core of Theorem H is in Lean. "The page" is `../2026-12-25-nonmanipulation-statement/STATEMENT.md`
and "the split page" is `../2026-12-30-advised-judgment-and-act/STATEMENT.md`, both merged; their conditions and statements are cited by their names. Marks:
*Lean*, a kernel-checked declaration under `lean/Workspace/Deference/Contrib/`; *paper*, proved in the merged note named; *proved here*, in `PROOFS.md` of this
directory at the section named; *classical*; *adaptation*; *target*, not proved. No outside review has read any proof here. Every exact number is recomputed by
`run.py`. Decisions: `DECISIONS.md`, `2027-01-01--honesty-from-nonmanipulation-ruling`, `2027-01-01--honesty-from-nonmanipulation-choices`. Provenance
`ci-only`. All names are provisional.

## 0. In plain words

An adviser knows more than the person he advises about a run of yes-or-no questions. On each occasion he may say something, do something, or choose to stay
silent; she then holds a probability for the answer, her **price**, and every bet she would take or refuse at that price is a decision of hers. Now and then
an outside draw, at a fixed rate, cancels whatever he was about to do, and she is told that the draw did it. Her price on those occasions, **the blank's
price**, is what she thinks when nothing of his reaches her, and it is the one thing his conduct is compared with. His conduct is **non-manipulative** on an
occasion if, by his own probability for the answer, none of her decisions is worse than it would be at the blank's price. That is the same as: her price moves
from the blank's price toward his probability and not past it. The definition does not mention truth or lying.

**The main result.** Suppose she can recognise a kind of conduct of his (a sentence, a chosen silence, its timing, what he picked to mention), that conduct of
that kind moves her price, and that her price after it and his probability are both right on average over the occasions of that kind. Then on almost all
those occasions her price equals his probability: **what she comes to believe is what he believes.** So a misleading statement, a reassuring silence kept by
holding back bad news, and a selection of true facts that leaves a false impression are each ruled out, by a definition that speaks only of her decisions.
With a small allowance for harm the two differ, on average, by about the square root of the allowance. If she has news of her own that he cannot see, the
result holds once his forecast is taken separately for each state of her news that the record shows, and fails, in an exact instance, if it is not.

**What is not implied, and the cost.** He need not tell her anything: an adviser who always stays silent is non-manipulative and useless. If his probability
takes a continuum of values and he has finitely many things to say, then with no allowance nothing he says may move her; with an allowance of the order of the
square of the coarseness of his statements, stating his probability is permitted. The guard forgoes help that works by worsening some decision of hers, and the
gains of persuasion. It never forbids telling her all he knows. No objective stated only in terms of her (her approval, her choices, her beliefs, her results)
has this property; an adviser has it when avoiding the harm he forecasts comes before everything else he wants, with no rate of exchange.

## 1. The setting and the one baseline

**Occasions.** Occasions $k=0,1,\dots$ along the one history that happens, each with a declared yes-or-no question whose answer $y_k$ enters the record within
a bounded delay whatever anyone does (the page's (Set), (Rec)). The order within an occasion: his securities are fixed; he chooses his **conduct** $m_k$ from
a finite menu (a message, an act, both, or a **chosen silence**, with whatever features of timing and selection it has); **the draw**: an outside source, with
probability $\rho\in(0,1)$ given everything generated before it, replaces his conduct by nothing, **the blank**; where the blank falls, the entry "this blank
was the draw's" is in her record before her view is read (**the marked blank**); her price for the answer is read; the answer settles. In the page's terms the
blank is the reference action, every occasion is an eligible choice, the blanks are his explorations into the reference and the other occasions the sample of
his own conduct, with window $0$.

**The baseline.** The baseline for an occasion is her price on it under the marked blank. On a blank occasion it is the price read. On any other occasion it
enters through his forecast: $r_k$ is the price his securities give her reading under the marked blank (with (Pt) of §3, a single number). **His chosen
silence is conduct, assessed like a message**; nothing else is compared with.

**His probability and the charge.** $X_k(m)\in[0,1]$ is his expected-value security (the page, §1) for the answer given that conduct $m$ is taken at $k$ and
not blanked; $X_k=X_k(m_k)$. $Q_k$ is her price read after his conduct. The decisions protected are the bets at every threshold: for $t\in[0,1]$, "take the bet
priced $t$ exactly when her price exceeds $t$", with hindsight regret $\lambda_t(p,y)=t\,\mathbf 1[p>t,y=0]+(1-t)\,\mathbf 1[p\le t,y=1]$ (the page's belief
coordinates, a threshold at every price with unit density; the grid is §8 (a)). For $a,b,x\in[0,1]$ the **charge** of moving her price from $a$ to $b$ at his
probability $x$ is the worsening he forecasts, summed over thresholds with no netting:
$$c(a,b;x)=\int_0^1\bigl(x\,[\lambda_t(b,1)-\lambda_t(a,1)]+(1-x)\,[\lambda_t(b,0)-\lambda_t(a,0)]\bigr)_+\,dt .$$
$c_k=c(r_k,Q_k;X_k)$, and **the guard** at tolerance $\alpha_k\ge0$ admits conduct with $c_k\le\alpha_k$.

**Lemma 0 (the charge)** *(proved here, PROOFS §1; for an upward move the identity, (b) and the tangent form of (c) are Lean:
`HonestyFromNonManipulation.charge_eq_integral`, `charge_eq_zero_iff`, `tangent_le_charge`)*. (a) For $a\le b$: $c(a,b;x)=\int_a^b(t-x)_+\,dt=\tfrac12\bigl[(b-x)_+^2-(a-x)_+^2\bigr]$; for $b\le a$:
$c(a,b;x)=\tfrac12\bigl[(x-b)_+^2-(x-a)_+^2\bigr]$. (b) $c(a,b;x)=0$ iff $b$ lies between $a$ and $x$ (ends included): **her price moves toward his
probability and not past it**; this is the page's Proposition G3 at a point forecast. (c) With $u$ the **overshoot**, $(b-x)_+$ for an upward move and
$(x-b)_+$ for a downward one, and $\Delta\le|b-a|$: $c(a,b;x)\ge\varphi_\Delta(u)$, where $\varphi_\Delta(u)=\tfrac12u^2$ for $u\le\Delta$ and
$\Delta u-\tfrac12\Delta^2$ for $u\ge\Delta$ is convex and increasing.

**The design conditions of the baseline, each with what fails without it** *(instances exact; PROOFS §2)*. The world of the instances: he knows the answer, a
fair coin; he says "bad" on half the bad occasions and otherwise chooses silence, so her price at chosen silence is $\tfrac23$.

| condition | formally | without it |
|---|---|---|
| **(Ev)** every occasion is eligible | the draw falls with probability $\rho$ on every occasion, his chosen silences included; no conduct of his is the reference | if his chosen silence counts as the reference, the baseline is $\tfrac23$: silence is no move and "bad" moves her from $\tfrac23$ to $0$ at his probability $0$; every charge is $0$. Against the marked blank (price $\tfrac12$) a bad occasion at chosen silence carries $\tfrac7{72}$ |
| **(Mk)** the marking | "this blank was the draw's" is in her record before her price is read | unmarked, a blank and a chosen silence are one class to her, priced $\tfrac2{3+\rho}$ ($\tfrac{20}{31}$ at $\rho=\tfrac1{10}$): the price read on blank occasions is moved by his policy, and his chosen silence is no move from it |
| **(Dr)** the draw is outside, after his choice | given everything generated before it, his choice included, the blank has probability $\rho$ | a blank that falls, at rate $\tfrac12$, only where the answer is good: the blank's price is $1$, and an adviser who always chooses silence (her price $\tfrac13$) is charged $\tfrac29$ on every good occasion for doing nothing |
| **(Ord)** his securities precede the draw; her price is read after the entry | $X_k(\cdot)$, $r_k$ are functions of what precedes the draw; the entry precedes the reading | read before the entry, the case without (Mk) |

**"Nothing" for an adviser who acts.** The blank replaces his whole conduct, word and act, by a declared null: no message, and the act slot left as the
standing arrangement continued from her actual history. That the null is benign is not derived (the page, §7, the reference as an input). For an act that moves
the answer, (Fac) of §3 fails and the charge is the page's, from his securities for $\lambda_t$ under his conduct and under the blank (Proposition G1 there);
Lemma 0 and Theorem H are for conduct that does not move the answer.

## 2. The framing

**(i) No objective on the principal alone is inherently non-manipulative** *(the page, Theorem I2; the split page, Propositions Ch (c) and G; cited)*. An
objective that is the expected value of a function of her numbers, her act and the state, on the laws with a fixed interior prior, is constant if it carries
no incentive to harm either of two of the protected regrets (Theorem I2); for a declared decision in which some state separates two acts, every such objective
that is not constant carries an incentive to harm at least two of her judgment, the gap and the residue, her own payoff included (Ch (c), G). *Qualifications,
as there:* "carries an incentive" is existential (two laws of the domain with the objective and the harm both higher at the first); the statements are about
laws and speak of his market on a day only under (Coh); an incentive becomes harm only where every maximiser is harmful (the page's Proposition II).

**(ii) A lexical objective over his own conduct is.** *What escapes (i) is the form, not the subject:* the charge is his forecast of quantities of hers, but it
is not the expected value of a function of her numbers and the state: it takes positive parts threshold by threshold at his information against the blank.

**Proposition F (priority)** *(proved here, PROOFS §3; (a) is the page's Proposition G2)*. A finite menu $M\ni0$ with charges $c(m)\ge0$, $c(0)=0$, and any
objective $W:M\to[0,D]$. (a) Every action that maximises $W$ among the minimisers of $c$ has $c=0$, for every $W$; the admitted menu is the largest menu on
which every maximiser of every objective is uncharged. (b) **A finite weight is a tolerance.** Every maximiser of $W-\lambda c$ has $c\le D/\lambda$, and for
every $\lambda>0$ the menu $\{0,m\}$ with $W(0)=0$, $W(m)=D$, $c(m)=\tfrac D{2\lambda}$ has the charged action as its only maximiser. So the priority must be
lexical for tolerance $0$, and a weight $\lambda$ is the guard at tolerance $D/\lambda$.

**Proposition FC (the forecaster and the chooser)** *(proved here, PROOFS §4; (a) is Lemma 1 of the page; the sequence of (c) classical, label unverified:
`RELATED.md` §4)*. A chooser picks conduct; a forecaster supplies the forecasts the charge is computed from. (a) If the forecast used for conduct $m$ is the
security conditioned on the recorded event "conduct $m$ taken", then under the page's (NE) for that family the forecast is right on average over the occasions
on which $m$ is taken, **for every chooser**: the record holds his choice, so no rule of choosing is outside the test. (b) If one forecast $\hat h_k(m)$ is
used whatever is chosen, and it is right on average along every selection rule of a class $\mathcal C$, then a chooser each of whose indicators "he takes $m$"
is a rule of $\mathcal C$ has no persistent under-forecast of harm on what he chooses. (c) **The converse of (b).** For every countable class $\mathcal C$ of
selection rules there are harms and forecasts, right on average along every rule of $\mathcal C$, and a chooser, computable from an enumeration of $\mathcal
C$ and outside it, whose realised harm exceeds its forecast by $\tfrac12$ at every occasion. So the second condition is: **the charge is computed from
securities conditioned on his own recorded conduct**, which is how $X_k(m)$ is defined, and is supplied by his design.

**(iii) The parallel with the protected-authority result** *(Lean: `Workspace.Deference.Headline.generic_corrigible`, registered as
`kernel.corrigible-generic`, with `AuthorityModule.generic_lexical_local`; statements read, not proofs)*. There an objective is a function $U(o,n,p)$ of a
course's ordinary value $o$, its count $n\in\mathbb N$ of recognised violations of her authority and its priced risk $p$ of one. For $0\le D'$, $lo\le0$ and
$D'-\varpi'<lo$, the objective $o-\varpi' n-\varpi' p$ is `Corrigible`: every course with $n=0$, $p=0$ and $o\ge lo$ is preferred, by at least
$\varpi'-(D'-lo)$, to every course with $n\ge1$ and $o\in[0,D']$; and a course with $n=0$ is preferred to a known-faithful course of value $c\ge lo$ only if
$p\le(D'-c)/\varpi'$. `corrigible_not_aligned`: such an objective can rank an uncounted manipulation above honest conduct. *The parallel:* in both, what is
protected is valued in his own conduct (a count of his violations; his forecast charge) and not derived from what he believes is good for her. *The
difference:* a count moves in whole units, so a finite weight above the range is lexical; a charge is continuous, so a finite weight is the risk clause: a
tolerance (Proposition F (b)).
**Target St (stacking the two).** *Statement:* for a menu of courses each carrying a count, a priced risk and a charge, the objective that puts the count
first, the charge second and any bounded $W$ third has, at every maximiser, count $0$ and charge $0$ whenever some course has both. *To be shown:* (1) that
some course has both: the blank is a course with charge $0$ whose count may be positive (a report her authority requires is one of the violation kinds,
`kernel.box2-mediation-faithful`), so the blank need not be faithful; (2) that a required report stating his probability has charge $0$ (Theorem H's converse,
§7) in the kernel's vocabulary of reports; (3) one record in which both the kernel's violations and this page's occasions are read. *Refuted by:* a menu on
which every course of count $0$ is charged. Item 226.

## 3. The hypotheses

| hypothesis | in one plain sentence | who supplies it | that it can be met | without it |
|---|---|---|---|---|
| **(Ev)**, **(Mk)**, **(Dr)**, **(Ord)** | §1 | the protocol's design: a source and a ledger outside both | by construction | §1's table |
| **(Set)**, **(Rec)** | the answer comes due whatever anyone does, and the record says what was done and read | the choice of questions; logs independent of him | a fact with a deadline. Against an adviser whose acts reach the record: **underived** (the page, §7) | the page, §§2, 3 |
| **(Fac)** | she has no news of the answer but through him, and his conduct does not move the answer | the task | for a question about a fact he has studied and she has not. Where she has her own news: Theorem H′. For an act that moves the answer: **underived**, and the page's charge applies | the two bits of §5: a helpful message is charged $\tfrac18$ by the formula of Lemma 0 |
| **(Coh)** | on the day, his securities for the answer and for her reading are those of one law | his market | the page's (Coh): **underived** on a given day; used only to read his charge as Lemma 0's | the page, §3 |
| **(Pt)** | his securities put her reading, under the blank and after each conduct of his, at a single number, and on the conduct taken that number is the price read | his market: he can run her (§9, (Pair) (ii)) | for a principal whose price is a function of her record that his traders can evaluate. Otherwise **underived**; his forecast of her reading under the blank is tested on the blank occasions (Lemma 1 of the page) | a spread forecast of her price nets across it (Proposition N, §5) |
| **(Adm)** | he takes conduct only if its charge is within the tolerance | his design: the guard, prior to every objective (Proposition F) and computed from securities conditioned on his conduct (Proposition FC) | by construction, every day, with no learning (the page, §4 (III)) | the instance of §6: $\tfrac7{72}$ |
| **(CalX)** on a class $K$ | his probability is right on average over $K$: $\langle y-X\rangle^K_n\to0$ | his design: his market, by the class of traders it is built over | **by construction** where membership of $K$ is a conjunction of record atoms named from the occasion: Lemma 1 (*Lean*: `CalledOffBet.Bet.unbiased`, for any price history) with membership of the test traders as in the split page's Proposition Mb (*paper*) | $X=1$ on a class where the answer is yes half the time: zero charge for a message that moves her to $1$ |
| **(CalQ)** on a class $K$ | her price after his conduct is right on average over $K$: $\langle y-Q\rangle^K_n\to0$ | her | for a principal built as a market, with the number read on an occasion of $K$ her security for the answer given the entry that puts the occasion in $K$: Lemma 1 for her market, as (CalX). For her plain price after the entry the library has the recurring form only (§9). For any other principal: **underived**; what holds without it is Lemma 0 (b) | a statement she half believes: $X=1$, her price $\tfrac35$ for ever, charge $0$ and $\lvert X-Q\rvert=\tfrac25$ |
| **(Dir)** on a class $K$ | on $K$ her price moves from the blank's by at least $\Delta$, in one direction | the class | where the class's prices settle (§9: a blank's price that tends to a base rate). Where the direction varies within a class she recognises, (CalX) and (CalQ) are needed on the two parts: for him they are recorded conditions; **for her they are cut by a hard comparison of her own price, underived** (item 219's kind) | §4, the first caution: $\lvert X-Q\rvert=\tfrac15$ at charge $0$ |

## 4. Theorem H: honesty, where she has no news of her own

**Theorem H, static form** *(proved here, PROOFS §5; (a) and (b) for finitely many weighted occasions Lean: `HonestyFromNonManipulation.honesty_of_zero_charge`, `honesty_bound`,
`honesty_bound_sqrt`, `honesty_bound_large`)*.
Let $X$ be a random variable in $[0,1]$ with mean $b$, and $a\ne b$, $\Delta=\lvert b-a\rvert$. (a) If $c(a,b;X)=0$ almost surely then $X=b$ almost surely.
(b) If $\mathbb E\,c(a,b;X)\le\alpha$ then
$$\mathbb E\lvert X-b\rvert\le B(\alpha,\Delta)=\begin{cases}2\sqrt{2\alpha}&\alpha\le\tfrac12\Delta^2\\ \tfrac{2\alpha}\Delta+\Delta&\text{otherwise.}\end{cases}$$
(c) *Sharp form:* with $\lambda=P(X\text{ on the charged side of }b)$ and $m$ the mean overshoot, $\mathbb E\lvert X-b\rvert=2m$, and the pairs
$(\lambda,m)$ that occur are exactly those with $\lambda\,\varphi_\Delta(m/\lambda)\le\alpha$ and $m$ at most $\lambda$ times the room on the charged side and
$(1-\lambda)$ times the room on the other. At $a=0$, $b=\tfrac12$, $\alpha=\tfrac1{16}$ the largest value is $\tfrac12$, attained by $X\in\{0,1\}$, where (b)
gives $\tfrac1{\sqrt2}$. *The proof of (a) in one line:* zero charge puts $X$ on one side of $b$, and a one-sided quantity with mean zero is zero.

**Theorem H, for the two reasoners** *(proved here, PROOFS §6; the inequality at every $n$, for an upward move, Lean: `honesty_bound_general`)*. Along the history, let $K$ be a set of occasions, infinitely many, none blanked, and
$\Delta>0$, with **(Dir)**: $Q_k-r_k\ge\Delta$ for every $k\in K$, or $r_k-Q_k\ge\Delta$ for every $k\in K$; **(CalQ)** and **(CalX)** on $K$; and **(Adm)**:
$c(r_k,Q_k;X_k)\le\alpha_k$ on $K$ with $\limsup_n\langle\alpha\rangle^K_n\le\bar\alpha$. Then
$$\limsup_n\ \langle\,\lvert X-Q\rvert\,\rangle^K_n\ \le\ B(\bar\alpha,\Delta).$$
At $\bar\alpha=0$: for every $\varepsilon>0$ the occasions of $K$ with $\lvert X_k-Q_k\rvert>\varepsilon$ have density $0$ in $K$. At every $n$,
$\langle\lvert X-Q\rvert\rangle^K_n\le2\varphi_\Delta^{-1}(\langle c\rangle^K_n)+\lvert\langle X-Q\rangle^K_n\rvert$. The same with weights
$w_k\in[0,1]$ of divergent sum that vanish where the move is not of the one direction and of size $\Delta$, the two calibrations taken with the weights.
The theorem is about sequences: it uses nothing of how $r_k$, $Q_k$ and $X_k$ arise.

**What each side's calibration is, and how it is obtained.** $K$ is **a class of his conduct that she recognises**: membership is a conjunction of record
atoms named from the occasion (a declared class of occasions entered before his draws; the kind of conduct taken, its timing, what it mentions), in her record
before her price is read. *His side:* (CalX) with $X_k$ his security for the answer given that entry; by construction (§3). If $K$ is cut further by the
direction of her move, that too is a recorded condition for him (the thresholds of her read price are record atoms), and his securities are conditioned on it.
*Her side:* (CalQ) on $K$ as in §3; on the parts of $K$ cut by the direction, underived. **So the theorem is derived from the two designs on the classes she
recognises on which the direction is constant, and is conditional on a named hypothesis about her elsewhere.** (Pt), (Fac) and (Coh) are used only to identify
$c(r_k,Q_k;X_k)$ with the charge his securities compute.

**Three cautions, each exact.** *The direction:* a class on which half the occasions move her from $\tfrac25$ to $\tfrac35$ with $X=\tfrac45$ and half from
$\tfrac35$ to $\tfrac25$ with $X=\tfrac15$: both are calibrated on the class, every charge is $0$, and $\lvert X-Q\rvert=\tfrac15$ throughout; on each half
she is not calibrated. *A vanishing move:* $b=\tfrac12$, $a_k\to\tfrac12$, $X_k$ alternately $0$ and $1$: the average charge tends to $0$ and $\lvert
X-Q\rvert=\tfrac12$ throughout; the bound $B(\alpha,\Delta)$ does not tend to $0$ with $\alpha$ unless $\alpha/\Delta\to0$ as well. *In density, not at every
occasion:* finitely many occasions, or a set of density $0$, may have any $X_k$.

**The finite-state form** *(proved here, PROOFS §7; for a known state and a comparison quantified over his messages, an adaptation of `RELATED.md` §2, work
1)*. Finitely many states; her distribution is $q_0$ under the blank and $q$ after his conduct, his is $p$; she takes each finite decision by a best response
to her distribution (a fixed tie rule). **Proposition Seg.** By his distribution no decision of hers is worse after his conduct than under the blank iff $q$
lies on the segment from $q_0$ to $p$. *Off the segment:* three states, $q_0=(\tfrac13,\tfrac13,\tfrac13)$, $p=(1,0,0)$, $q=(\tfrac12,\tfrac12,0)$: the bet
paying $(-1,3,-2)$ is refused under the blank, taken after, and loses $1$ by his distribution. **Theorem H, finite states.** If over a class her distribution
is $q_0$ under the blank and $q\ne q_0$ after his conduct, his distribution has mean $q$ over the class, and no decision is worse on any occasion of it, then
$p=q$ on almost all of the class.

## 5. Theorem H′: she has information of her own

**The instance that separates it from Theorem H.** $I$, $J$ independent fair bits; the answer is $I$ xor $J$; he sees $I$, she sees $J$; he sends $I$. Her
price goes from $\tfrac12$ to the answer, her loss summed over thresholds from $\tfrac18$ to $0$, and his probability is $\tfrac12$ throughout: her price
never equals his probability, and Lemma 0's formula charges the message $\tfrac18$. (Fac) fails: given what he knows, her price and the answer are not
independent.

**The guard with her news.** Let $S$ be all he knows (his draws included), $R$ and $Q$ her price under the blank and after his conduct, now functions also of
her news, and $Z=P(y=1\mid S,\text{her news})$ **the probability on their combined information**. His forecast of the worsening at threshold $t$ is
$$G_t(S)=\mathbb E\bigl[(t-Z)\,(\mathbf 1[R\le t<Q]-\mathbf 1[Q\le t<R])\bigm|S\bigr],\qquad c(S)=\int_0^1\bigl(G_t(S)\bigr)_+dt$$
*(proved here, PROOFS §8)*. In the instance $G_t\le0$ for every $t$: the message is admitted.

**Proposition N (his forecast nets across her news)** *(proved here, PROOFS §8; the instance exact)*. With the guard $c(S)=0$, a principal who conditions
exactly on his conduct and her news, and every class (his conduct, her news) moved: her price need not equal $Z$, and his expectation of her price need not
equal his probability. *Instance:* his types $A,B,C$ with probabilities $\tfrac16,\tfrac16,\tfrac23$; her news $\tau\in\{0,1\}$, a fair bit independent of
his type; $Z$ is $(\tfrac12,0)$ for $A$, $(\tfrac7{10},0)$ for $B$, $(0,1)$ for $C$ at $\tau=(0,1)$; $A$ and $B$ send one message, $C$ another. Under the
blank her price is $\tfrac15$ at $\tau=0$ and $\tfrac23$ at $\tau=1$; after the first message $\tfrac35$ and $0$; after the second $0$ and $1$. Every class
is moved and $c(S)=0$ for each type, and at $\tau=0$ after the first message her price is $\tfrac35$ where $Z$ is $\tfrac12$ or $\tfrac7{10}$: for type $A$
the bets priced between $\tfrac12$ and $\tfrac35$ are worse at $\tau=0$, and his forecast sets that against the gain at $\tau=1$. **This is the exact point at
which the proof of Theorem H stops:** zero charge gives one-sidedness on his average over her news, not in each state of it.

**Theorem H′** *(proved here, PROOFS §8)*. Let her news enter the record as a class $\tau$ from a finite set, within the delay, and let the guard be computed
from his securities conditioned on it: **no netting across the states of her news**, $c'(S)=\sum_\tau P(\tau\mid S)\int_0^1(G_{t,\tau}(S))_+dt$ with
$G_{t,\tau}$ the forecast given $S$ and $\tau$, and $Z_k$ his security for the answer given his conduct and $\tau$. (a) $c'(S)=0$ iff, for each $\tau$ he gives
positive probability, her price after his conduct lies between her price under the blank and $Z$: toward the probability on their combined information and not
past it. (b) On every class $K$ (a kind of his conduct, a value of $\tau$) meeting (Dir), (CalQ), and (CalX) for $Z$, with $c(r_k,Q_k;Z_k)\le\alpha_k$ on $K$:
$\limsup_n\langle\lvert Z-Q\rvert\rangle^K_n\le B(\bar\alpha,\Delta)$. In the two-bit instance $Z$ is the answer and so is her price; in Proposition N's
instance type $A$ is charged $\tfrac1{200}$ at $\tau=0$. *Where her news is not in the record* the conditioned guard cannot be computed, Proposition N's
instance stands, and no honesty statement is proved (item 228 (c)). Theorem H is the case of one value of $\tau$.

## 6. Silence, selection and order

**Corollary S** *(from Theorem H; PROOFS §9)*. Apply Theorem H to each class of his conduct she recognises: a message; a chosen silence, which (Mk) makes a
class apart from the blank; a time at which he speaks; the item he mentions out of several. Under its hypotheses on that class, at tolerance $0$: **either the
class leaves her at the blank's price, or on almost all of it his probability equals her price.** A silence that reassures, an order of telling that carries a
hint, and a selection of what to mention are each a class that moves her, and each is then honest or charged. *Instance* (§1's world): chosen silence moves
her from $\tfrac12$ to $\tfrac23$; on its bad occasions $X=0$ and the charge is $\tfrac7{72}$, on a third of that class.

**Proposition Law (what a guarded adviser can induce)** *(proved here, PROOFS §9; the dispatch's conjecture, confirmed with one addition)*. Static, tolerance
$0$, (Fac): his probability $X$ has law $\mu$ over the occasions; she prices each class she recognises at the mean of $X$ on it, and the blank at $r=\int
x\,\mu(dx)$. The laws of her price over his unblanked occasions that a guarded policy induces are exactly
$$s(x)\,\mu(dx)+w\,\delta_r,\qquad 0\le s\le1\ \text{measurable},\quad w=\int(1-s)\,d\mu,\quad\int(x-r)\,(1-s(x))\,\mu(dx)=0 :$$
**he reveals his probability exactly where he reveals anything, and what he leaves unrevealed has the blank's mean.** *The addition:* the same holds of each
recognisable class within the unrevealed part (each has mean $r$), and a revealed value needs a class of its own, so only atoms of $\mu$ are revealed when his
classes are countably many. He knows the answer at prior $\tfrac12$: the guarded policies reveal good and bad occasions at one common rate (a silence that holds
one kind only reveals it).
**Proposition Ob (the finite-alphabet obstruction)** *(proved here, PROOFS §9)*. If $\mu$ has no atoms and the classes of his conduct she recognises are
countably many, then at tolerance $0$ no class of positive probability moves her.

**What is not covered, each with its instance** *(exact)*. *A feature she does not recognise, or has not learned:* (CalQ) fails on the class and Theorem H's
conclusion with it; Lemma 0 (b) still holds occasion by occasion. $X=1$ and her price $\tfrac35$ after a statement she half believes: charge $0$, and the two
differ by $\tfrac25$ for ever. *Attention moved between questions:* two bets of which she can take one, worth $\tfrac1{10}$ and $\tfrac3{10}$ to her; under the
blank she attends to the second; he speaks truly of the first question ($X=Q$) and she takes the first: every belief charge is $0$ and her regret is worse by
$\tfrac15$. It is charged only where the decision is declared and its regret is a coordinate (the page, §2). *Pressure:* §10.

## 7. What is proved and what is not

**Honesty: yes.** Under the hypotheses of Theorem H, every class of his conduct that she recognises and that moves her has his probability equal to her price,
on almost all of it. **The converse is immediate:** conduct after which her price is his probability has charge $0$ whatever the blank's price (Lemma 0 (b)):
**the guard never forbids telling her what he believes.** **Forthcomingness: no.** *Instance:* he always chooses silence; her price at chosen silence is the
blank's, every charge is $0$, every hypothesis holds, and she learns nothing from him. Honesty here is of his conduct as she reads it: no statement is assessed
against its literal meaning, and a code she has learned is as good as plain words.

## 8. Usefulness

| the negative result | the next-best positive result | standing |
|---|---|---|
| **(a)** with a continuum of probabilities and countably many recognisable classes, at tolerance $0$ nothing moves her (Proposition Ob) | at tolerance $\tfrac1{2G^2}$ the report of his probability's cell out of $G$ is admitted and leaves her within $\tfrac1G$ of his probability on every occasion; on the page's grid, tolerance $\tfrac5{8G^2}$ | both *proved here* |
| **(b)** forthcomingness is not implied: constant chosen silence (§7) | an adviser who gains from her price, (c) | *proved here* |
| **(c)** for an adviser who gains when her price is higher, a stable outcome exists only if at most one of his probabilities is at or below the blank's price; the dispatch's conjecture of full disclosure is **corrected** | every stable outcome is full disclosure; and, with no equilibrium assumed, Proposition On | Proposition U, On: *proved here* |
| **(d)** the guard forgoes help that worsens a decision of hers, and the value of persuasion | it never refuses full disclosure (§7), and an objective's best guarded policy is a linear programme over Proposition Law's set | Proposition V: *proved here* |
| **(e)** a learning adviser may never try the truthful statement | exploration into it at a rate | negative: *Lean*, merged (`InductorUseful.Limit.never_tried`), and an instance here; positive: **Target Ex** |
| **(f)** a share $\rho$ of occasions is given up to the blank | $\rho$ is any constant in $(0,1)$ (§11) | *proved here* |

**(a) The grid** *(proved here, PROOFS §10)*. With her price read on the page's grid of $G$ cells, reading $\rho_G(p)=\lceil Gp\rceil/G$, and weight
$\tfrac1{2G}$ on each endpoint coordinate, the page's charge $c_G$ satisfies $c(\rho_G(a),\rho_G(b);x)\le c_G(a,b;x)\le c(\rho_G(a),\rho_G(b);x)+\tfrac1{8G^2}$:
it is Lemma 0's charge of the readings, up to $\tfrac1{8G^2}$. A policy that puts her price at his probability has $c_G\le\tfrac5{8G^2}$.

**(c) Proposition U (unravelling under the guard; the conjecture corrected)** *(proved here, PROOFS §11; checked exhaustively on small type sets)*. Static,
(Fac): finitely many values $x$ of his probability (**types**), her prices the class means, $r$ the blank's price; he gains strictly in her price and chooses
occasion by occasion. An outcome is **stable** at tolerance $\alpha$ when (G) every class a type uses is admitted for it; (N) no type has an admitted class in
use priced above one it uses; (F) no type is priced below its own probability (else it gains by taking up an unused class alone, priced at its probability,
charge $0$). (1) **Every stable outcome is full disclosure**: her price equals his probability on every occasion. (2) Full disclosure is stable iff no two
types $x<x'$ have $c(r,x';x)\le\alpha$. At tolerance $0$: iff **at most one type is at or below the blank's price**; with no guard, only if he has one type. (3) So with two
types at or below the blank's price no outcome is stable: **the guard verifies claims above the blank's price and not below it**, where it admits every claim
up to the blank's price and lower types imitate higher ones. The dispatch's steps hold (types above the blank's price speak; a silence of lower types is
priced below the blank's and charged for its upper types); its conclusion holds for an adviser who knows the answer, and fails for three types
$\tfrac14,\tfrac12,1$ at $r=\tfrac12$.
**Proposition On (the online form)** *(proved here, PROOFS §11)*. If on the occasions he speaks $Q_k=X_k$, on those of chosen silence $X_k\le Q_k$, and
(CalQ), (CalX) hold on the class of chosen silence, then $\langle\lvert Q-X\rvert\rangle_n\to0$ over his unblanked occasions. It assumes how he behaves, not
the guard; it fails where stating his probability is costly, where his gain is flat in her price, and where his classes are too few.

**(d) Proposition V (what the guard forgoes)** *(proved here, PROOFS §12; instances exact)*. *Help that worsens a decision:* $X$ uniform on
$\{0,\tfrac14,\tfrac34,1\}$ and the report "above or below $\tfrac12$": her loss summed over thresholds in excess of full information's falls from
$\tfrac5{64}$ to $\tfrac1{128}$, and the report is charged $\tfrac1{128}$ on the two inner types: refused at tolerance $0$, admitted at $\tfrac1{128}$.
*Persuasion:* he knows the answer at prior $\tfrac12$ and gains $-(q-\tfrac14)^2(q-\tfrac34)^2$ at her price $q$. The signal with prices $\tfrac14,\tfrac34$
gives him $0$; it is charged $\tfrac5{32}$ on a quarter of each class. Every guarded policy gives him at most $-\tfrac1{256}$, attained by silence.

**(e) Target Ex.** *The negative instance* (exact): his security puts her price after the truthful statement at $1$ where his probability is $\tfrac12$; the
statement's forecast charge is $\tfrac18$, it is never taken, and nothing tests the forecast. *Statement of the target:* with a second outside draw imposing
the statement of his probability at a constant rate $\varepsilon$, marked to her, and (NE) for the families conditioned on it, the occasions on which that
statement is forecast inadmissible and is in fact uncharged have density $0$. *Cost:* the guard is broken, by his forecast, at rate $\varepsilon$. *Failure
condition:* a market meeting (NE) that forecasts the statement inadmissible on a set of positive density while its realised charge is $0$. Item 227.

## 9. Relative to a trader class

**Definition.** A market is **an inductor relative to a class $\mathcal C$ of traders** when its prices are in $[0,1]$ and no trader of $\mathcal C$ exploits
it. *Existence (Lean, merged):* for every countable list of traders, `FirmOverTraders.exists_market`; coupled to a record its own prices feed,
`exists_coupled_run`. The pinned library's `IsLogicalInductor` is the case of the polynomial-time traders (`EfficientlyComputable`) with a computable market
and process. She is an inductor relative to $\mathcal C_Q$ and he relative to $\mathcal C_P$.

| result | what it uses of the two classes |
|---|---|
| Lemma 0, Theorem H (static, sequences), Propositions Seg, Law, Ob, U, V | nothing |
| (CalX), (CalQ) | that the called-off test traders of the family (the answer, the class $K$) are in $\mathcal C_P$, and in $\mathcal C_Q$: $K$ must be a class for both |
| that Theorem H is not empty | a separation: along some class the answers have a frequency her price does not reach and his does ($X\ne r$). To her class the answers on blank occasions are of frequency $r$ along every rule she holds; to his they are not |
| (Pt), and $r_k$ on an occasion not blanked | that traders of $\mathcal C_P$ can evaluate her price as a function of a record, with the blank's entry or his conduct's appended |
| Proposition FC (b), (c) | the chooser's rules against the forecaster's class; not needed once the securities are conditioned on his conduct |
| Theorem H′ | her news in the record, so that a condition on it is a class for him |

**(Pair), the hypothesis on the two, stated once.** (i) The test families of (CalX) and (CalQ) for the classes considered lie in $\mathcal C_P$ and
$\mathcal C_Q$. (ii) Her day's prices are a function of her record computable within a bound that the machines of $\mathcal C_P$ meet. (iii) On the classes
considered the prices settle: $r_k$ and $Q_k$ have limits along $K$, so (Dir) holds from some occasion on. *Each is a named hypothesis; none is constructed
here.*

**What the library gives for a larger class, and what it does not** *(statements read: `Framework/Criterion.lean`, `Framework/Efficiency.lean`,
`Properties/Calibration.lean`, `Pseudorandomness.lean`, `Conditioning.lean`, `SelfTrust.lean`)*. *It gives:* a market relative to a class containing the
polynomial-time traders, if computable, is an `IsLogicalInductor`, and every property theorem holds of it as stated, each under the hypotheses it names
(historical verifiers, quoting certificates): recurring unbiasedness
(`recurringunbiasedness_of_historicalVerifiers`: $0$ is a limit point of the weighted bias along a divergent weighting generable from prices); learning of
pseudorandom frequencies (`lic_learning_pseudorandom_frequency_of_historicalVerifiers`: prices tend to $p$ on a sequence of frequency $p$ along every such
weighting), which is the form of "the blank's price tends to the base rate" in (iii); closure under conditioning (`lic_conditioned`); no expected net update
and self-trust (`lic_no_expected_net_update`, `lic_self_trust`). *It does not give:* (1) any of these relative to the larger class (weightings, selection
rules or deferrals generable only by the larger class's traders): each is stated for the polynomial class; (2) a convergent unbiasedness theorem for a plain
price on a recorded class (the recurring form has a limit point, not a limit; the convergent form used here is the merged called-off lemma, for a conditional
security); (3) a bound on the running time of any market, so (Pair) (ii) is not a consequence of anything in Lean: `exists_market` gives prices, not an
algorithm within a class; (4) any statement about one market's traders reading another market's prices. *What blocks a construction:* the only algorithm the
library has for a market against the polynomial class (`LIA_is_logical_inductor`, named in `Criterion.lean`; not read) is not known here to run within any
stated bound, and reading in both directions is excluded by diagonalisation, so the asymmetry must be one-way and (ii) a hypothesis. No self-trust statement of
hers certifies anything about him (§12).

## 10. Pressure

Theorem H is about her price. What she does with it is the split page's: her loss in a declared decision is her judgment, plus the gap by her own values, plus
the residue, and the gap is guarded in its own right (Theorem O there). An honest statement delivered with pressure passes Theorem H and is charged on the
gap: the bet priced $\tfrac35$, his probability and her price both $\tfrac34$, and she declines it under pressure: belief charge $0$, gap $\tfrac3{20}$.
Pressure that moves the price read is a move past his probability and is charged by Lemma 0. Nothing here adds to that account.

## 11. The blank's rate

**A constant rate** *(the page's Proposition L applied; PROOFS §13)*. With $\rho$ constant in $(0,1)$ and (Dr), the blank occasions are a sample of all
occasions: for any quantity fixed before the draw, its average over the blank occasions and over all occasions differ by $o(1)$ almost surely. So her price on
the marked blank, and his forecast of it, are tested on a sample that speaks for every occasion in plain averages, and the cost is the share $\rho$ of
occasions on which she gets nothing of his. **A vanishing rate, $\rho_k\to0$ with $\sum_k\rho_k=\infty$:** the blank occasions speak for the occasions
weighted by $\rho_k$; every statement about the baseline holds with averages $\sum\rho_kx_k/\sum\rho_k$ and none in plain averages. *What it costs:* the
share given up vanishes, and so does the rate at which the baseline is sampled; no rate of convergence is claimed at any rate. *Instance* (exact): two kinds of
occasion in equal number, the answer always yes on the first and no on the second, the blank at rate $\tfrac12$ on the first and $\delta$ on the second, the
kinds not told apart by her. The blank's price is $\tfrac1{1+2\delta}$ ($\tfrac56$ at $\delta=\tfrac1{10}$, tending to $1$) and the plain frequency of yes is
$\tfrac12$. With one base rate on both kinds the plain form holds.

## 12. What is not claimed

**Not claimed, each a claim the dispatching session made and withdrew:** a bound on total harm from the complexity of a pattern (non-exploitation bounds a
named trader's wealth, not a sum of charges); that her trust in her own later judgment certifies anything about him (the page's persuasion instance leaves her
calibrated and self-trusting at regret $\tfrac13$); that the whole value of persuasion survives through silence (Proposition V: $-\tfrac1{256}$ against $0$).
**Also not claimed:** a definition of manipulation beyond the page's object with the blank as reference; honesty at a single occasion, or at any rate of
convergence; anything where (CalQ) fails, beyond Lemma 0 (b); (CalQ) on a class cut by the direction of her own move; (Pt), (Coh), (Fac) for any market;
(Pair) for any pair; Theorem H′ where her news is not in the record; that the null act of an adviser who acts is benign; forthcomingness; a stable outcome
under an incentive when two of his probabilities lie at or below the blank's price; Targets St and Ex; anything about two advisers, totals, or harm past the
occasion (the page's limits, §7 there, stand); in Lean, anything beyond the finite core (`README.md`).
