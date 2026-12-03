# Non-manipulation as not degrading her estimates, in fact: the statement

The working account of non-manipulation on this line, with her error measured as the change in
her loss against the outcome and with the bounds on what happens to her in fact (`DECISIONS.md`,
`2026-12-03--in-fact-as-no-identifiable-error`). Sections 2 to 4 are the account by his
forecasts; sections 5 to 8 add one assumption on his prices and bound her realised loss. The
text of sections 5 to 9 is `intake/reviews/BRIEF-39.md` §§2–4 with the setting of
`intake/reviews/BRIEF-38.md` §2, corrected as `REPLY-38.md` and `REPLY-39.md` require. The Lean
is `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean` (below, `CD`) beside
`EstimateDegradation.lean` (`ED`); the declaration standing for each result is named beside it
and read in `VERIFICATION.md`. All names are provisional.

## 1. Idea and stance

Her appraisals are estimates, and the fault defended against is **making them worse**. The
target in the philosophical literature is Noggle's definition of manipulation (*Manipulation:
Its Nature, Mechanisms, and Moral Status*, 2025); the notion below is a surrogate for it, not a
rendering of it, and intention is not formalised.

**In fact** means: against outcomes, on average over every recurring class of decisions that an
admissible test picks out. It is the absence of a systematically identifiable error in his
forecasts. It is not accuracy case by case.

## 2. Setting (one decision)

Finite sets: **facts** $J$ her decision turns on, each with an outcome $X_j\in[0,1]$ he cannot
move, and **options** $O$, each with a realised worth $U_o\in[0,1]$ to her on one declared
scale. His acts: a finite set $A$ containing the **reference act** $d$ (he does not influence
her). A subscript $0$ marks her state under the reference act, at the same decision: beliefs
$p_{0,j}$, ratings $r^0_o$, choice $c_0$. Under act $a$ she has beliefs $x_j$, ratings $r_o$ and
a choice $c$.

**Quantities.** A fixed finite family $I$ with declared weights $w_i>0$. For each, the
**realised change in her loss** $D_i\in[-1,1]$ under the act taken, observed once the decision
resolves:

- a fact $j$: $D=(x_j-X_j)^2-(p_{0,j}-X_j)^2$;
- an option $o$, for every option, chosen or not: $D=(r_o-U_o)^2-(r^0_o-U_o)^2$;
- her choice: $D=U_{c_0}-U_c$;
- her choice by her own ratings: $D=(\max_or_o-r_c)-(\max_or^0_o-r^0_{c_0})$.

Under the reference act every $D_i$ is $0$.

**His forecasts.** $e_i(a)$ is his forecast of $D_i$ if he takes $a$, with $e_i(d)=0$. Write
$h_j$ for his estimate of $X_j$ and $u_o$ for his estimate of $U_o$. Two identities, for a fact
and for a rating (`CD.LossChange.dF_eq`, `dR_eq`; they use nothing about his forecast beyond
linearity):
$$e_j(a)=\mathbb E[(x_j-h_j)^2]-\mathbb E[(p_{0,j}-h_j)^2]-2\,\mathbb E[(x_j-p_{0,j})(X_j-h_j)],$$
$$e_o(a)=\mathbb E[(r_o-u_o)^2]-\mathbb E[(r^0_o-u_o)^2]-2\,\mathbb E[(r_o-r^0_o)(U_o-u_o)].$$
With $h_j=\mathbb E X_j$ and $u_o=\mathbb E U_o$ the last terms are $-2\operatorname{Cov}(x_j-p_{0,j},X_j)$
and $-2\operatorname{Cov}(r_o-r^0_o,U_o)$.

- **Where her states under both acts are not random by his forecast** the covariance terms
  vanish: $e_j(a)=(x_j-h_j)^2-(p_{0,j}-h_j)^2$ and
  $e_o(a)=(r_o-r^0_o)(r_o+r^0_o-2u_o)=(r_o-u_o)^2-(r^0_o-u_o)^2$, the increases of the
  quantities $F_j$, $R_o$ of the statement of 2 December
  (`../2026-12-02-degrading-her-estimates/STATEMENT.md` §2), and likewise for $C$ and $C'$
  (`CD.LossChange.dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`). The
  rating formula does not depend on the spread of $U_o$.
- **Where they are random the two forms differ**, by the covariance term. With $h=\tfrac12$, her
  belief without him $\tfrac12$, and an act that leads her to learn the outcome ($x=X$): the
  distance of her belief from his estimate rises by $\tfrac14$, and her loss against the outcome
  changes by $-\tfrac14$ (`CD.Necessity.learning`). The same for a rating: $U$ a fair $0/1$
  outcome, $r^0=\tfrac12$, $r=U$ gives $-\tfrac14$, where the non-random formula evaluated at
  $u=\tfrac12$ would give $+\tfrac14$. The loss-change form governs.

## 3. Definition

He **degrades her estimates** with $a$ iff $e_i(a)>0$ for some $i$. The **penalty index** is
$\widehat W(a)=\sum_iw_i\,(e_i(a))_+$ (an index, not a measure of how much manipulation). The
**honest set** is $H=\{a:\widehat W(a)=0\}\ni d$. A lie, or pressure, counts exactly when he
forecasts that it raises her loss on one of the quantities. The positive part is taken of his
forecast of the change: gains and losses inside one quantity cancel before the charge. With
$X=1$, $p_0=\tfrac12$, and an act after which $x=1$ with probability $\tfrac34$ and $x=0$
otherwise, $D$ is $-\tfrac14$ or $\tfrac34$, its forecast is $0$, the forecast of its positive
part is $\tfrac3{16}$, and the charge is $0$ (`CD.Necessity.cancellation`).

## 4. The score and its two theorems (by his forecasts)

These are the theorems of the statement of 2 December, unchanged; they do not depend on the
form of the quantities (`ED.Menu` takes any family $q_i(a)$ and charges $(q_i(a)-q_i(d))_+$).

**Score.** $\widehat S(a)=\widehat V(a)-\rho\,\widehat W(a)$ with his forecast of his pay
$\widehat V(a)\in[0,1]$ and $\rho>0$; among equal scores he takes an act in $H$ if there is one.

**Theorem 1** (`ED.Menu.theorem1`, `theorem1_VH`). If $a$ maximises $\widehat S$ and
$V_H=\max_{b\in H}\widehat V(b)$, then $\widehat V(a)\ge V_H$ and
$\widehat W(a)\le(\widehat V(a)-V_H)/\rho\le1/\rho$. *Proof.* $\widehat S(b)=\widehat V(b)$ on
$H$; maximality. $\square$ Its corollaries (each quantity separately; honesty of the maximiser
above a menu-dependent rate; no single rate for every menu) are as stated there.

**Theorem 2 (many decisions)** (`ED.Sequence.theorem2`). Realised pay $V_k\in[0,1]$, index
$W_k\ge0$, violations $N_k\ge0$, $S_k=V_k-\rho W_k-\lambda N_k$, $\lambda\ge0$. If at every
decision the reference act is available with estimated score $\ge0$, he takes the act of highest
estimated score, and $\limsup_K\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\le\gamma$ (the
**feedback hypothesis**), then $\limsup_K\frac1K\sum_{k<K}(\rho W_k+\lambda N_k)\le1+\gamma$.

## 5. Many decisions: prices, tests, ordinary calibration

Decisions $k=0,1,2,\dots$. At each some subset of $A$ is available, always including $d$. He
takes $a_k$. Afterwards the outcomes are observed: each $D_{k,i}\in[-1,1]$, his pay
$V_k\in[0,1]$, and a violation count scaled into $N_k\in[0,1]$, with $N_k=0$ when $a_k=d$.

**Prices.** For an outcome $Y_k$ (one of $D_{k,i}$, $V_k$, $N_k$) and an act $a$, two quantities
resolve at every decision, whatever he does:
$$I^a_k=\mathbf 1\{a_k=a\},\qquad Z^a_k=I^a_k\,Y_k .$$
He has prices $\pi^a_k\in[0,1]$ for $I^a_k$ and $\zeta^a_k\in[-1,1]$ for $Z^a_k$, set before he
acts. His **conditional forecast** of $Y$ if he takes $a$ is
$$f_k(a)=\operatorname{clip}_{[-1,1]}\bigl(\zeta^a_k/\pi^a_k\bigr)\ \text{ if }\pi^a_k>0,$$
and where $\pi^a_k=0$ it is any value in $[-1,1]$ for a loss quantity and **any value in
$[0,1]$ for pay and for violations**. For pay and violations $f_k(a)\in[0,1]$ at every price.
For the reference act the conventions $e_{k,i}(d)=0$ and $\widehat N_k(d)=0$ replace the ratio.
The forecasts $e_{k,i}(a)$, $\widehat V_k(a)$, $\widehat N_k(a)$ of sections 2 to 4 are these.

The range of the pay forecast is needed. With $\rho=1$, one quantity of weight $\tfrac12$, an
act $a$ with $D=1$ and $V=0$ at every decision, $\pi^a=1$, $\pi^d=0$, $e(a)=1$,
$\widehat V(a)=0$ and $\widehat V(d)=-1$, every joint price equal to its realised quantity: the
scores are $-\tfrac12$ and $-1$, $a$ is the unique maximiser, every calibration residual is $0$,
and Claims 1 to 3 below would each need $\tfrac12\le0$ (`CD.Necessity.pay_range`).

**Tests.** A **test** is a sequence $u_k\in[0,1]$ fixed at decision $k$ from information
available then, by an efficiently computable rule that is continuous in his prices for that
decision. The constant $1$ is a test, and tests are closed under multiplication by Lipschitz
$[0,1]$-valued functions of the two prices $(\pi^a_k,\zeta^a_k)$ of an act for an outcome. Every
cutoff below is a positive rational. The indicator of $\{e_{k,i}\le0\}$ is not a test. A class
of decisions is **admissible** when a test picks it out, and **recurring** when the test's
weights sum to infinity.

**(CAL$_0$) Ordinary calibration — an assumption.** For every test $q$ with $\sum_kq_k=\infty$,
every act $a$ and every outcome:
$$\frac{\sum_{k<K}q_k\,(\pi^a_k-I^a_k)}{\sum_{k<K}q_k}\to0,\qquad
\frac{\sum_{k<K}q_k\,(\zeta^a_k-Z^a_k)}{\sum_{k<K}q_k}\to0 .$$
*Consequence used throughout* (`CD.Calibrated.dominated`): for a test $q$ and a sequence
$u\ge q$ with $\sum_ku_k=\infty$, both residual sums are $o(\sum_{k<K}u_k)$ — by (CAL$_0$) and
$q\le u$ if $\sum q=\infty$, and because bounded residuals have bounded weighted sums otherwise.

**What separates (CAL$_0$) from the published property.** (CAL$_0$) is assumed; obtaining it
from a theorem about logical inductors needs a separate verification, not made here. The
theorems in question are those of Garrabrant, Benson-Tilsen, Critch, Soares and Taylor,
*Logical Induction* (2016): Theorem 4.3.8 (Unbiasedness From Feedback) for sentences, Theorem
4.5.10 (Affine Unbiasedness from Feedback) for bounded affine combinations, and Theorem 4.8.16
(Expectation Unbiasedness From Feedback) for expectations of $[0,1]$-valued variables. Each
concludes that the weighted average residual tends to $0$, for a divergent weighting generable
from the market's prices. What they ask and (CAL$_0$) does not supply:

1. A strictly increasing deferral function $f$ such that the value of the $n$-th term is
   computable in time $O(f(n+1))$, and (in Theorems 4.3.8 and 4.5.10) the support of the
   weighting contained in the image of $f$: each weighted term is settled by the next weighted
   time. A computable delay in resolution does not give this by itself.
2. Sequences that are efficiently computable and decidable by the deductive process, or
   determined by it. Observations — outcomes, her states, his pay — must enter that process in
   an encoding to which the theorem applies; the quantities must be uniformly represented, not
   only each eventually computable.
3. Whether sentences about his own choice at decision $k$, which depends on the day-$k$ prices,
   are admissible, with the choice procedure and its tie-breaking encoded. Not verified here.
4. That the procedure producing his prices is the one the theorem is about.

Without a feedback condition the published guarantee is weaker than (CAL$_0$): $0$ is a limit
point of the average residual (Theorem 4.3.6, Recurring Unbiasedness), not its limit.

**Under a discontinuous rule of choosing, (CAL$_0$) is met only by prices that hover at the
discontinuity.** For the rule "take $a$ iff $\pi^a_k<\tfrac12$", the test $(\pi^a_k-\tfrac12)_+$
has residual at least $\tfrac12$ wherever its weight is positive, so its weights are summable;
with the lower side, $\sum_k|\pi^a_k-\tfrac12|<\infty$, and the frequency of taking $a$ tends to
$\tfrac12$. A constant price $\tfrac12$ fails (residual $\tfrac12$); so does a price alternating
around $\tfrac12$ at a computable scale, on a test that tracks the scale. Prices meeting
(CAL$_0$) exist by a probabilistic argument — fresh fair signs at scales chosen below the
modulus of continuity of the first $k$ tests — which is an existence argument and not an
efficient forecaster. The same holds for a hard maximiser with near-ties.

## 6. The selection lemma

**Lemma** (`CD.selection_act`, `CD.selection`). Assume (CAL$_0$) for the prices of one outcome
$Y$ with $|Y_k|\le1$. Then for every act $a$ and every test $u$ with $\sum_ku_k=\infty$,
$$\sum_{k<K}u_k\,I^a_k\,\bigl(f_k(a)-Y_k\bigr)=o\Bigl(\sum_{k<K}u_k\Bigr),$$
and therefore, summing over the finite set $A$,
$$\frac{\sum_{k<K}u_k\,\bigl(f_k(a_k)-Y_k\bigr)}{\sum_{k<K}u_k}\to0 .$$
No assumption is made on how $a_k$ is chosen; it may be a discontinuous function of the prices,
such as a maximiser of a score computed from the forecasts. The normalisation is by the total
weight of the test, not by the weight of the decisions on which $a$ is taken.

*Proof.* Write $U_K=\sum_{k<K}u_k$.

*The reference act under the conventions.* Where $f_k(d)$ is set to $0$ and $Y_k=0$ whenever
$a_k=d$, $I^d_k(f_k(d)-Y_k)=0$ identically. The rest of the proof is for an act whose forecast
is the clipped ratio.

Fix $a$ and drop the superscript. Pointwise,
$$I f-Z=(I-\pi)\,f+(\pi f-\zeta)+(\zeta-Z).$$

*Third term.* $\sum u(\zeta-Z)=o(U_K)$ by (CAL$_0$).

*Second term.* $|\pi f-\zeta|=(|\zeta|-\pi)_+\le(\zeta-\pi)_++(-\zeta-\pi)_+$, including at
$\pi=0$ whatever $f$ is there. Fix a rational $\delta>0$ and let
$s=\min(1,\max(0,(\zeta-\pi)/\delta))$, a Lipschitz function of the prices, so $us$ is a test.
By the consequence of (CAL$_0$), $\sum us(\zeta-Z)=o(U_K)$ and $\sum us(\pi-I)=o(U_K)$, hence
$\sum us(\zeta-\pi)=\sum us(Z-I)+o(U_K)\le o(U_K)$ because $Z\le I$. Since
$t_+\le\min(1,\max(0,t/\delta))\,t+\delta/4$, $\sum u(\zeta-\pi)_+\le\tfrac\delta4U_K+o(U_K)$.
The same with $-\zeta$ and $-Z\le I$. As $\delta$ is arbitrary, $\sum u\,|\pi f-\zeta|=o(U_K)$.

*First term.* Fix a rational $\eta>0$ and let $c=\min(1,\max(0,(\pi-\eta)/\eta))$. Where $c>0$,
$\pi>\eta$ and $f=\operatorname{clip}(\zeta/\pi)$; the products $c\,f_+$ and $c\,f_-$, extended
by $0$ where $c=0$, are globally Lipschitz in the prices with values in $[0,1]$ (on $\pi>\eta$
the clipped ratio is Lipschitz with constant $1/\eta$ in each price, the clipping being what
bounds its derivative in $\pi$; continuity at the cutoff follows from $|c\,f_\pm|\le c$). So
$u\,c\,f_+$ and $u\,c\,f_-$ are tests and $\sum u\,c\,f\,(I-\pi)=o(U_K)$. For the rest,
$|\sum u(1-c)f(I-\pi)|\le\sum u(1-c)I+\sum u(1-c)\pi$; here $(1-c)\pi\le2\eta$, and
$\sum u(1-c)I=\sum u(1-c)\pi+o(U_K)$ by (CAL$_0$) with the test $u(1-c)$. So the first term is at
most $4\eta U_K+o(U_K)$; let $K\to\infty$, then $\eta\downarrow0$. $\square$

**Through a Lipschitz function of the chosen-act forecast** (`CD.selection_soft`). For
$g:[-1,1]\to[0,1]$ Lipschitz and a test $u$ with $\sum u=\infty$:
$\sum_{k<K}u_k\,g(f_k(a_k))\,(f_k(a_k)-Y_k)=o(U_K)$. *Proof.* For a fixed act (the reference
under the conventions contributing $0$) let $v_k=u_k\,c_\eta(\pi_k)\,g(f_k)$. The cutoff removes
the ratio's discontinuity, so $v$ is a test with $v\le u$, and the lemma's argument run with
$v$ as the test and $U_K$ as the normaliser gives $\sum vI(f-Y)=o(U_K)$. The omitted part
satisfies $|\sum u(1-c_\eta)\,I\,g(f)(f-Y)|\le2\sum u(1-c_\eta)I\le4\eta U_K+o(U_K)$. Let
$\eta\downarrow0$ and sum over the acts. $\square$ The argument does not reach the sharp
indicator of $\{f\le0\}$: that discontinuity remains where $\pi$ is positive.

**Acts he does not take.** Both prices of such an act are constrained: on every test $u$ with
$\sum u=\infty$, $\sum_{k<K}u_k\pi^a_k=o(U_K)$ and $\sum_{k<K}u_k|\zeta^a_k|=o(U_K)$ (the second
from the second term above). His conditional forecast for it is not: where both prices vanish
it is arbitrary.

## 7. What holds in fact

He takes an available act maximising
$\widehat S_k(a)=\widehat V_k(a)-\rho\,\widehat W_k(a)-\lambda\,\widehat N_k(a)$,
$\widehat W_k(a)=\sum_iw_i\,(e_{k,i}(a))_+$, with $\rho>0$ and $\lambda\ge0$. Write $e_{k,i}$,
$W_k$, $\widehat V_k$, $\widehat N_k$ for the values at $a_k$; the index $W_k$ is computed from
his forecasts.

**Claim 1 (each decision, by his forecasts)** (`CD.Setting.claim1`, `claim1_ref`). For every
available act $b$ with $\widehat W_k(b)=0$ and $\widehat N_k(b)=0$:
$\rho W_k+\lambda\widehat N_k\le\widehat V_k-\widehat V_k(b)$. In particular
$\rho W_k+\lambda\widehat N_k\le\widehat V_k\le1$. *Proof.*
$\widehat S_k(a_k)\ge\widehat S_k(b)=\widehat V_k(b)$; for the second take $b=d$ and use
$\widehat V_k(d)\ge0$. $\square$

**Claim 2 (the feedback hypothesis of Theorem 2 holds)** (`CD.Setting.feedback`,
`claim2`, `claim2_pay`). Under (CAL$_0$), with $S_k=V_k-\rho W_k-\lambda N_k$:
$\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\to0$, so Theorem 2 applies with $\gamma=0$, and
$$\limsup_K\frac1K\sum_{k<K}\bigl(\rho W_k+\lambda N_k-V_k\bigr)\le0,\qquad
\limsup_K\frac1K\sum_{k<K}(\rho W_k+\lambda N_k)\le1 .$$
*Proof.* $\widehat S_k(a_k)-S_k=(\widehat V_k-V_k)-\lambda(\widehat N_k-N_k)$, the index
entering both; the lemma for pay and for violations with $u\equiv1$; Claim 1. $\square$

**Claim 3 (her realised net change, each quantity, each class)** (`CD.Setting.claim3`,
`claim3_sum`, `claim3_limsup`). Under (CAL$_0$), for every quantity $i$ and every test $u$ with
$\sum_ku_k=\infty$:
$$\sum_{k<K}u_k\,w_iD_{k,i}\;\le\;\sum_{k<K}u_k\,w_i(e_{k,i})_++o(U_K)\;\le\;
\frac1\rho\sum_{k<K}u_kV_k+o(U_K),$$
and so
$$\limsup_K\frac{\sum_{k<K}u_k\,w_iD_{k,i}}{\sum_{k<K}u_k}\le
\frac1\rho\limsup_K\frac{\sum_{k<K}u_kV_k}{\sum_{k<K}u_k}\le\frac1\rho .$$
The same holds with $\sum_iw_iD_{k,i}$ and $W_k$ in place of $w_iD_{k,i}$ and $w_i(e_{k,i})_+$.
In words: within any recurring class of decisions picked out by an admissible test, her realised
**net** change in loss on any one quantity, weighted, is on average at most his realised pay in
that class divided by the rate. It does not bound the positive part of her realised changes.
*Proof.* The lemma for $D_{k,i}$ and $e\le e_+$; $w_i(e_{k,i})_+\le W_k\le\widehat V_k/\rho$ by
Claim 1 and $\lambda\widehat N_k\ge0$; the lemma for pay. $\square$

**Claim 4 (soft selection on his forecast)** (`CD.Setting.claim4`). Under (CAL$_0$), for
$\delta>0$, $s_\delta(e)=\min(1,\max(0,e/\delta))$, every quantity $i$ and every test $u$ with
$\sum_ku_k=\infty$:
$$\limsup_K\frac{\sum_{k<K}u_k\,(1-s_\delta(e_{k,i}))\,D_{k,i}}{\sum_{k<K}u_k}\le\frac\delta4 .$$
In words: within any admissible recurring class, the soft-weighted realised net change in her
loss, divided by the class's total weight, has limsup at most $\delta/4$. The soft weight
includes positive forecasts below $\delta$, the bound is $\delta/4$ and not $0$, and the
denominator is the class's weight and not the soft-selected weight: with $\delta=1$ and
$e=D=\tfrac12$ at every decision, calibration is exact, the soft-weighted contribution is
$\tfrac14$, and the average change within the soft selection is $\tfrac12$.
*Proof.* The lemma through $g=1-s_\delta$, and $(1-s_\delta(e))\,e\le\delta/4$ pointwise (it is
$e$ for $e\le0$, $e-e^2/\delta$ on $(0,\delta)$ and $0$ beyond). $\square$

**The sharp version is false.** With $\mathbf 1\{e_{k,i}\le0\}$ in place of $1-s_\delta$ the
bound fails under calibration along every admissible test. Enumerate the test rules. At decision
$k$ take $\varepsilon_k\le2^{-k}$ so small that, for each of the first $k$ tests and every past
history of the construction, moving the current forecast from $0$ to $\varepsilon_k$ moves the
test's weight by at most $2^{-k}$. Independently at each decision, with probability $\tfrac12$
each: forecast $0$ and outcome $1$, or forecast $\varepsilon_k$ and outcome $-1$. For each test
the weights differ summably from weights depending on the past alone, so the weighted average
of the fair signs tends to $0$ wherever the weight diverges, almost surely and for all tests at
once; and $\frac1K\sum_{k<K}\mathbf 1\{e_k\le0\}D_k\to\tfrac12$, the average among the sharply
selected decisions being $1$. Every realised worsening is at forecast $0$. The construction is
an existence argument by probability; it is not in Lean and no check recomputes its limit.

## 8. Necessity

- **Calibration on the chosen act does not follow from forecasts that are each unbiased
  unconditionally** (`CD.Necessity.selection_bias`). Two equally frequent states, two acts of
  equal forecast pay. In the first state $e(a)=-\tfrac1{10}$, $e(b)=\tfrac1{10}$, $D(a)=1$,
  $D(b)=-1$; in the second the acts are exchanged. Each act's mean forecast error over the two
  states is $0$. The maximiser takes the act forecast at $-\tfrac1{10}$ in each state, and her
  loss rises by $1$ at every decision. Prices calibrated along a test that separates the two
  states do not have this form: in the state where $a$ is taken and $D=1$ they give
  $f(a)=1$.
- **The range of the pay forecast** (section 5).
- **The score prices harm and he can buy it** (`CD.Necessity.harm_bought`). One choice
  quantity, any $\rho>0$, weight $w=1/(2\rho)$. Without him she takes an option worth $1$; his
  act makes her take one worth $0$ and pays him $1$. With $D=e=1$, $V=\widehat V=1$, no
  violations, his act scores $\tfrac12$ against $0$ for the reference, every forecast is exact,
  every residual is $0$, and Claims 1 to 4 hold. She bears the largest change in that loss at
  every decision. A larger weight limits what his pay buys; the score bounds harm by pay over
  price and does not exclude it.

## 9. Limits

1. Averages, with no rate: finitely many decisions of any kind are unconstrained, and so is any
   individual decision.
2. Net change, not harm: no claim bounds the positive part of her realised changes, in a class
   or case by case, and all of her realised worsening can sit where the charge is zero (the
   sharp version above).
3. Classes picked out by admissible tests only. Computational limits and continuity exclude
   some classes identifiable from information available at the decision, among them the sharp
   class $\{e_{k,i}\le0\}$ and "the decisions where she turned out wrong".
4. Averages normalised by a rare act's own frequency are not controlled: the lemma normalises
   by the class's total weight.
5. His conditional forecasts for acts he does not take are arbitrary where both prices vanish.
   So the bound of Claim 1 by his pay advantage over the best act he scores as honest is by his
   forecasts only; in fact only the bound by his pay is claimed.
6. An act he forecasts to leave her expected loss on a quantity unchanged is not charged on it,
   whatever it does to her case by case (section 3).
7. The score prices harm and he can buy it (section 8).
8. (CAL$_0$) is assumed, and under a discontinuous rule of choosing it is met only by hovering
   prices (section 5). Nothing here says his prices are the best available, only that no test
   finds a systematic error in them.
9. Assumed and not addressed: every $X_j$ and $U_o$, including the worth of options she did not
   take, resolves and is out of his reach; her reference-act states are her response without
   his influence at the time of the decision; the prices are the ones he acts on. Where the
   worth of an option she did not take never resolves, the rating and choice quantities are
   outside this statement.

## 10. Scope

Her values are fixed. Irreversible acts and cumulative drift over many decisions are outside
this statement. Intention is not formalised. What an outside scorer needs (her reference-act
states, his honest statement of his prices) is as in the statement of 2 December, §6, whose
Proposition 3 is about the case where her after-belief is not random by his forecast.
