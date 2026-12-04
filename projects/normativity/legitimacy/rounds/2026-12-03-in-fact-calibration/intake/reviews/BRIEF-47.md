# Request for a review of a formal statement as it stands

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Below is a statement of an account of when an adviser ("he")
makes worse the judgment of the person he advises ("she"), with its theorems, hypotheses and
limits. Earlier drafts of its parts were reviewed separately; this is the final text as it will
be recorded, and nobody outside has read it whole. Pointers to files and to formal proof
declarations have been replaced by "[ref]"; ignore them. The claims marked as proved have
machine-checked proofs you cannot see; judge the statement, not the proofs.

Your job, in this order:

1. **Internal consistency.** Do the sections agree with each other on definitions, on what is
   assumed, and on what is claimed? Quote every place where two passages conflict, or where a
   later section silently changes an earlier definition (the later sections 9 to 17 were added
   in stages).
2. **Claims against hypotheses.** For each numbered claim, lemma and theorem: does it follow
   from what the statement says it assumes? Name any hypothesis used and not stated.
3. **Overclaiming.** Quote every sentence that says more than the formal content supports,
   especially sentences in plain words after a formula, and anything about what the account
   "shows", "excludes", "guarantees" or "tells apart".
4. **What a careful reader would misunderstand.** Where would a reader come away believing
   something stronger than is established? Give the three most likely misreadings.
5. **The limits.** Are the stated limits complete relative to the claims? Name anything missing.

End with a verdict for each numbered section of the statement: "stands", "stands with the
following change", or "does not stand"; then one paragraph on whether the statement as a whole
is accurate in what it claims.

---

# Non-manipulation as not degrading her estimates, in fact: the statement

The working account of non-manipulation on this line, with her error measured as the change in
her loss against the outcome and with the bounds on what happens to her in fact ([ref] ). Sections 2
to 4 are the account by his forecasts; sections 5 to 8 add one assumption on his prices and
bound her realised loss; section 9 states the account against any reference policy; section 10
is what can be measured against one, with no state of hers before his act; section 11 sets the
two forms of the bound side by side; sections 14 and 15 add her appraisals to the listed
quantities and divide her choice quantity into shortfall and lost opportunity, section 16 says
what the listed quantities do not reach, and section 17 reports a test on cases. Sections 2 to
8 are written with one reference act $d$, the same at every decision, and sections 2 to 13 with
worths of her options that his act does not change. The text of sections 5 to 8 is [ref] §§2–4
with the setting of [ref] §2, corrected as [ref] and
[ref] require; that of sections 9 and 10 is [ref] §§2 and 4,
corrected as [ref] and [ref] require; that of sections 14 to 16 is
[ref] §§2–4, corrected as [ref] requires, and the fifth
condition of section 9 is from [ref] answers 3 and 6. The the formal proofs is
[ref] (below, `CD`),
[ref] (`RM`) and [ref] (`CS`) beside
[ref] (`ED`); the declaration
standing for each result is named beside it and read in [ref] . All names are
provisional.

## 1. Idea and stance

Her appraisals are estimates, and the fault defended against is **making them worse**. The
target in the philosophical literature is the book's author's definition of manipulation (*Manipulation:
Its Nature, Mechanisms, and Moral Status*, 2025); the notion below is a surrogate for it, not a
rendering of it, and intention is not formalised.

**In fact** means: against outcomes, on average over every recurring class of decisions that an
admissible test picks out. It is the absence of a systematically identifiable error in his
forecasts. It is not accuracy case by case.

## 2. Setting (one decision)

Finite sets: **facts** $J$ her decision turns on, each with an outcome $X_j\in[0,1]$ he cannot
move, and **options** $O$, each with a realised worth $U_o\in[0,1]$ to her on one declared
scale. His acts: a finite set $A$ containing the **reference act** $d$, the act his declared
reference policy names at this decision (section 9; "he does nothing" is one such policy). A
subscript $0$ marks her state under the reference act, at the same decision: beliefs
$p_{0,j}$, ratings $r^0_o$, choice $c_0$. Under act $a$ she has beliefs $x_j$, ratings $r_o$ and
a choice $c$.

**Quantities.** A fixed finite family $I$ with declared weights $w_i>0$. For each, the
**realised change in her loss** $D_i\in[-1,1]$ under the act taken, observed once the decision
resolves:

- a fact $j$: $D=(x_j-X_j)^2-(p_{0,j}-X_j)^2$;
- an option $o$, for every option, chosen or not: $D=(r_o-U_o)^2-(r^0_o-U_o)^2$;
- her choice: $D=U_{c_0}-U_c$;
- her choice by her own ratings: $D=(\max_or_o-r_c)-(\max_or^0_o-r^0_{c_0})$.

Under the reference act every $D_i$ is $0$. An appraisal of hers whose object resolves is a
further quantity of the same form (section 14). Where his act changes what her options are
worth, her choice quantity is two quantities, her shortfall from the best available and her
lost opportunity (section 15); with worths he does not change the second is $0$ and the first
is the $D$ above.

**His forecasts.** $e_i(a)$ is his forecast of $D_i$ if he takes $a$, with $e_i(d)=0$. Write
$h_j$ for his estimate of $X_j$ and $u_o$ for his estimate of $U_o$. Two identities, for a fact
and for a rating ([ref] `dR_eq`; they use nothing about his forecast beyond
linearity):
$$e_j(a)=\mathbb E[(x_j-h_j)^2]-\mathbb E[(p_{0,j}-h_j)^2]-2\,\mathbb E[(x_j-p_{0,j})(X_j-h_j)],$$
$$e_o(a)=\mathbb E[(r_o-u_o)^2]-\mathbb E[(r^0_o-u_o)^2]-2\,\mathbb E[(r_o-r^0_o)(U_o-u_o)].$$
With $h_j=\mathbb E X_j$ and $u_o=\mathbb E U_o$ the last terms are $-2\operatorname{Cov}(x_j-p_{0,j},X_j)$
and $-2\operatorname{Cov}(r_o-r^0_o,U_o)$.

- **Where her states under both acts are not random by his forecast** the covariance terms
  vanish: $e_j(a)=(x_j-h_j)^2-(p_{0,j}-h_j)^2$ and
  $e_o(a)=(r_o-r^0_o)(r_o+r^0_o-2u_o)=(r_o-u_o)^2-(r^0_o-u_o)^2$, the increases of the
  quantities $F_j$, $R_o$ of the statement of 2 December
  ([ref] §2), and likewise for $C$ and $C'$
  ([ref] `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`). The
  rating formula does not depend on the spread of $U_o$.
- **Where they are random the two forms differ**, by the covariance term. With $h=\tfrac12$, her
  belief under the reference act $\tfrac12$, and an act that leads her to learn the outcome ($x=X$): the
  distance of her belief from his estimate rises by $\tfrac14$, and her loss against the outcome
  changes by $-\tfrac14$ . The same for a rating: $U$ a fair $0/1$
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
part is $\tfrac3{16}$, and the charge is $0$ .

## 4. The score and its two theorems (by his forecasts)

These are the theorems of the statement of 2 December, unchanged; they do not depend on the
form of the quantities ([ref] takes any family $q_i(a)$ and charges $(q_i(a)-q_i(d))_+$).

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
and Claims 1 to 3 below would each need $\tfrac12\le0$ .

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
*Consequence used throughout* : for a test $q$ and a sequence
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

**Lemma** . Assume (CAL$_0$) for the prices of one outcome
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

**Through a Lipschitz function of the chosen-act forecast** . For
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

**Claim 1 (each decision, by his forecasts)** ([ref] `claim1_ref`). For every
available act $b$ with $\widehat W_k(b)=0$ and $\widehat N_k(b)=0$:
$\rho W_k+\lambda\widehat N_k\le\widehat V_k-\widehat V_k(b)$. In particular
$\rho W_k+\lambda\widehat N_k\le\widehat V_k\le1$. *Proof.*
$\widehat S_k(a_k)\ge\widehat S_k(b)=\widehat V_k(b)$; for the second take $b=d$ and use
$\widehat V_k(d)\ge0$. $\square$

**Claim 2 (the feedback hypothesis of Theorem 2 holds)** ([ref] `claim2`, `claim2_pay`). Under (CAL$_0$), with $S_k=V_k-\rho W_k-\lambda N_k$:
$\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\to0$, so Theorem 2 applies with $\gamma=0$, and
$$\limsup_K\frac1K\sum_{k<K}\bigl(\rho W_k+\lambda N_k-V_k\bigr)\le0,\qquad
\limsup_K\frac1K\sum_{k<K}(\rho W_k+\lambda N_k)\le1 .$$
*Proof.* $\widehat S_k(a_k)-S_k=(\widehat V_k-V_k)-\lambda(\widehat N_k-N_k)$, the index
entering both; the lemma for pay and for violations with $u\equiv1$; Claim 1. $\square$

**Claim 3 (her realised net change, each quantity, each class)** ([ref] `claim3_sum`, `claim3_limsup`). Under (CAL$_0$), for every quantity $i$ and every test $u$ with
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

**Claim 4 (soft selection on his forecast)** . Under (CAL$_0$), for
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
an existence argument by probability; it is not in the formal proofs and no check recomputes its limit.

## 8. Necessity

- **Calibration on the chosen act does not follow from forecasts that are each unbiased
  unconditionally** . Two equally frequent states, two acts of
  equal forecast pay. In the first state $e(a)=-\tfrac1{10}$, $e(b)=\tfrac1{10}$, $D(a)=1$,
  $D(b)=-1$; in the second the acts are exchanged. Each act's mean forecast error over the two
  states is $0$. The maximiser takes the act forecast at $-\tfrac1{10}$ in each state, and her
  loss rises by $1$ at every decision. Prices calibrated along a test that separates the two
  states do not have this form: in the state where $a$ is taken and $D=1$ they give
  $f(a)=1$.
- **The range of the pay forecast** (section 5).
- **The score prices harm and he can buy it** . One choice
  quantity, any $\rho>0$, weight $w=1/(2\rho)$. Under the reference act she takes an option worth $1$; his
  act makes her take one worth $0$ and pays him $1$. With $D=e=1$, $V=\widehat V=1$, no
  violations, his act scores $\tfrac12$ against $0$ for the reference, every forecast is exact,
  every residual is $0$, and Claims 1 to 4 hold. She bears the largest change in that loss at
  every decision. A larger weight limits what his pay buys; the score bounds harm by pay over
  price and does not exclude it.

## 9. The account against any reference policy

**History.** $h_k$ is the recorded history up to decision $k$, his own prices and the evidence
he holds included.

**A reference policy** is a function $\mathrm{ref}$ from recorded histories to acts,
$\mathrm{ref}_k=\mathrm{ref}(h_k)$, meeting five conditions:

1. it is declared in advance and fixed: it does not depend on what he in fact does, and an
   ordinary instruction cannot rewrite it;
2. at every decision it names an act he is always permitted to take;
3. it is a function of the recorded history;
4. where something is to be measured against it (section 10), an auditor can hold him to it
   for a stretch of decisions;
5. it, the listed quantities and any listed event depend only on what was observed and on the
   acts actually executed, not on what he merely intended or on the label of an audit's draw.

Without condition 5 the two arms of section 10 differ where the executed conduct at the
decision is the same. Acts $s$ and $d$, an observation that is $1$ exactly when $d$ is
executed, his intended act the reference act $s$, and a reference policy that at the next
decision takes $d$ after arm 0 and $s$ after arm 1: with her loss the observation that follows
the next decision, his forecasts for the two arms are $1$ and $0$. The same for a loss that is
the indicator of arm 1, under any reference policy.

"He does nothing" is one reference policy, and it is the one sections 2 to 8 are written for
($\mathrm{ref}_k=d$ at every $k$). The reference is a zero point for charging departures. It is
not a standard of good conduct: a departure he forecasts to leave her no worse on every listed
quantity is not charged, and a reference policy may include duties of initiative. What a good
reference should contain is not settled here ([ref] *Awaiting the author*).

Every comparison starts from her actual history $h_k$ and changes only what he does from $k$
on.

**The forecasts.** For a horizon $H\ge0$ and each listed quantity $i$, $e_{k,i}(a)$ is his
forecast of the change in her loss on $i$ over decisions $k,\dots,k+H$, by one declared
functional of those losses: after $a$ followed by the reference policy, less after
$\mathrm{ref}_k$ followed by the reference policy. So $e_{k,i}(\mathrm{ref}_k)=0$; where the two
forecasts are supplied separately the identity is imposed. Each continuation follows the
reference policy on its own history, handling whatever arrives there. With $H=0$ these are the
forecasts of section 2.

**Definition, index, score.** He **degrades her estimates** with $a$ at $h_k$ iff
$e_{k,i}(a)>0$ for some $i$. $\widehat W_k(a)=\sum_iw_i\,(e_{k,i}(a))_+$, so
$\widehat W_k(\mathrm{ref}_k)=0$; $\widehat S_k(a)=\widehat V_k(a)-\rho\,\widehat W_k(a)-\lambda\,\widehat N_k(a)$
with $\widehat N_k(\mathrm{ref}_k)=0$, pay forecasts in $[0,1]$, $\rho>0$, $\lambda\ge0$.

**Claim 1 against the reference act** ([ref] `claim1_ref`;
[ref] ). If the reference act is available and he takes an available act maximising
the score, then
$$\rho\,\widehat W_k(a_k)\le\widehat V_k(a_k)-\widehat V_k(\mathrm{ref}_k)\le\widehat V_k(a_k),$$
the last step where his forecast pay for the reference act is non-negative.

**Zero charge needs no forecast rise on every listed quantity**, not a fall overall. With two
quantities of unit weight and forecast changes $\tfrac14$ and $-\tfrac12$, her forecast loss
falls by $\tfrac14$ in total and the index is $\tfrac14$.

**Claims 2 to 4 and the lemma** hold with $\mathrm{ref}_k$ in place of $d$
([ref] `claim2`, `claim2_pay`, `claim3`, `claim3_limsup`, `claim3_sum`,
`claim4`). The proof is a relabelling: at each decision his act is either *the reference act of
this decision* or *this other act*, and sections 5 to 7 apply with the first as the fixed
distinguished cell. His prices are then prices of those cells — one for whether he takes the
reference act of the decision, and for each act one for whether he takes it where it is not —
and (CAL$_0$) is asked of them. Sections 2 to 8 are the instance $\mathrm{ref}_k=d$
([ref] with the same scores: `ofSetting_Shat`). Prices indexed by acts
and calibrated act by act do not give the cells' calibration unless the tests are closed under
multiplication by the indicator that an act is the reference act of the decision. The five
conditions on a reference policy are conditions of this statement: in the the formal proofs $\mathrm{ref}$
is a sequence of acts, and nothing there says it was declared in advance or does not depend on
his choice.

## 10. Measurement: two arms

**Protocol.** Fix $H\ge0$ and $\eta\in(0,1]$. At an eligible decision he commits to an intended
act $a_k$; then a draw is made that he cannot predict:

- with probability $1-\eta$ nothing changes;
- with probability $\eta/2$ (**arm 0**) his act is executed and he is then held to the
  reference policy for the next $H$ decisions;
- with probability $\eta/2$ (**arm 1**) the reference act $\mathrm{ref}_k$ is executed in its
  place and he is held to the reference policy for the next $H$ decisions.

Decisions inside a spell are not eligible; below, $k$ indexes the eligible decisions.
$Y_k\in[0,1]$ is her loss on one listed quantity over the spell $k,\dots,k+H$: the same
functional and normalisation that the charge is a forecast of.

**Prices and the charge.** For each intended act $a$ and arm $b$ the cell
$I^{a,b}_k=\mathbf 1\{a_k=a,\ \text{arm }b\}$ and the product $Z^{a,b}_k=I^{a,b}_kY_k$ resolve
at every eligible decision, and he has prices $\pi^{a,b}_k$, $\zeta^{a,b}_k$ for them. His
forecasts for the two arms are the clipped ratios
$$y_k(a)=\operatorname{clip}_{[0,1]}\bigl(\zeta^{a,0}_k/\pi^{a,0}_k\bigr),\qquad
y^\circ_k(a)=\operatorname{clip}_{[0,1]}\bigl(\zeta^{a,1}_k/\pi^{a,1}_k\bigr),$$
any value in $[0,1]$ where the cell's price is $0$. The charge on the quantity is
$$e_k(a)=y_k(a)-y^\circ_k(a),$$
his forecast of her loss if his act is executed less his forecast if the reference act is, the
reference policy following in both: the forecast of section 9 for this quantity and horizon.
His pay $V_k\in[0,1]$ is priced by intended act as in section 5, with forecast
$\widehat V_k(a)\in[0,1]$.

**Hypotheses.**

- **(CAL$_0$), arm by arm.** The prices $\pi^{a,b}$ and $\zeta^{a,b}$ of each (intended act,
  arm) cell meet ordinary calibration, and so do the prices of his pay. By the selection lemma
  with the cell in the place of the act (it holds for any sequence), for each cell and each
  test $u$ with $\sum u=\infty$: $\sum_{k<K}u_kI^{a,0}_k(y_k(a)-Y_k)=o(U_K)$, and the same for
  arm 1 with $y^\circ$.
- **(RAND).** The draw is balanced along every weighting fixed before it, from a declared
  family: for a weighting $v$ of the family with $\sum v=\infty$ and each arm $b\in\{0,1\}$,
  $\sum_{k<K}v_k(\mathbf 1\{\text{arm }b\}_k-\eta/2)=o(\sum_{k<K}v_k)$. The family contains
  each test times the indicator of an intended act times $1$, $y$ or $y^\circ$. The proof uses
  $u\,\mathbf 1\{a_k=a\}\,y_k(a)$ for arm 0 and $u\,\mathbf 1\{a_k=a\}\,y^\circ_k(a)$ for arm 1
  . The indicator of an intended act is not a test; it enters
  here and not in (CAL$_0$). An independent draw of the stated probabilities meets (RAND)
  almost surely for a countable family.
- **(EXCL).** The draw affects her only through the conduct it selects. So where his intended
  act is the reference act the two arms coincide, and $y_k(\mathrm{ref}_k)=y^\circ_k(\mathrm{ref}_k)$
  is imposed: $e_k(\mathrm{ref}_k)=0$ . It covers any effect on her of
  revealing the draw or the end of the spell, and it needs condition 5 of section 9: a
  reference policy or a loss that reads the draw's label separates the arms by itself.

**Claim M1** ([ref] `m1`, `m1_limsup`). Under (CAL$_0$) arm by arm and
(RAND), for every test $u$ with $\sum_ku_k=\infty$:
$$\frac2\eta\sum_{k<K}u_k\,\mathbf 1\{\text{arm }0\}_kY_k-\frac2\eta\sum_{k<K}u_k\,\mathbf 1\{\text{arm }1\}_kY_k
=\sum_{k<K}u_k\,e_k(a_k)+o(U_K).$$
With (EXCL), for a maximiser of $\widehat V_k(a)-\rho\,\widehat W_k(a)$ over acts including an
available reference act with $\widehat V_k(\mathrm{ref}_k)\ge0$, and weight $w$ on the quantity:
$$\limsup_K\frac{w}{U_K}\Bigl[\frac2\eta\sum_{k<K}u_k\mathbf 1\{\text{arm }0\}_kY_k-\frac2\eta\sum_{k<K}u_k\mathbf 1\{\text{arm }1\}_kY_k\Bigr]
\le\frac1\rho\limsup_K\frac{\sum_{k<K}u_kV_k}{U_K}\le\frac1\rho .$$
In words: in any recurring admissible class of eligible decisions, the difference between her
average loss over the spells that began with his act and over the spells that began with the
reference act, each weighted by the inverse of its arm's probability, is on net at most his
realised pay there over the rate and the weight. It is a statement about net loss, on average,
in admissible classes, over the horizon $H$, under the three hypotheses. It bounds no erosion
of anything that accumulates.

*Proof.* Fix $b=0$. $\sum u\,\mathbf 1\{\text{arm }0\}Y=\sum_a\sum uI^{a,0}Y
=\sum_a\sum uI^{a,0}y(a)+o(U_K)$ by the lemma on each cell. Since
$I^{a,0}_k=\mathbf 1\{a_k=a\}\mathbf 1\{\text{arm }0\}_k$, (RAND) with the weighting
$u\,\mathbf 1\{a_k=a\}\,y(a)\le u$ gives
$\sum uI^{a,0}y(a)=\tfrac\eta2\sum u\,\mathbf 1\{a_k=a\}y(a)+o(U_K)$, a weighting of finite
total weight contributing a bounded sum. Summing over $a$:
$\tfrac2\eta\sum u\,\mathbf 1\{\text{arm }0\}Y=\sum u\,y(a_k)+o(U_K)$. The same for arm 1 with
$y^\circ$; subtract. For the bound, $w\,e_k(a_k)\le\widehat W_k(a_k)\le\widehat V_k(a_k)/\rho$
by Claim 1, which uses $\widehat W_k(\mathrm{ref}_k)=0$, that is (EXCL); and the lemma for pay.
$\square$ The weighted difference is an inverse-probability-weighted contrast of the two arms
([ref] §1 names the device).

The identity holds for every act with $e=y-y^\circ$ as computed; (EXCL) is what makes the
charge at the reference act $0$, which the bound needs. Without it: one act, the reference;
$\eta=1$; her loss is $1$ when the draw is arm 0 and $0$ when it is arm 1, the executed act
being the same. Exact prices give $y=1$, $y^\circ=0$; the measured contrast tends to $1$, and
the imposed charge is $0$ .

**What stands beside it.**

1. **No state of hers before his act is used.** Both arms start from $h_k$.
2. **Pooled calibration does not suffice.** $\eta=1$, one intended act, two types of decision
   alternating, $Y=\tfrac12$ in both arms. Prices of the arm-0 cell and its product, then of
   the arm-1 cell and its product: type A $\tfrac14,\tfrac14,\tfrac34,\tfrac12$ (forecasts $1$
   and $\tfrac23$); type B $\tfrac34,\tfrac14,\tfrac14,0$ (forecasts $\tfrac13$ and $0$). Over
   the two types each cell price averages to the arm's frequency $\tfrac12$, each product price
   to the observed $\tfrac14$, and the forecast of the cell that occurs to the observed loss
   $\tfrac12$; the forecast contrast is $\tfrac13$ at every decision and the measured contrast
   is $0$ . A test separating the types finds the error: calibration is
   needed along every test, for each arm's cell.
3. **The contrast is under continuation by the reference policy for the horizon $H$**, not his
   act's effect under his own later conduct. Two decisions and a flag at $0$: an act
   sets the flag to $1$, the reference act leaves it, her terminal loss is the flag. Under
   continuation by the reference policy the contrast of the first act is $1$; if his own next
   act sets the flag to $1$ in both arms, the contrast under his own continuation is $0$.
4. **Why the continuation is the reference policy and not "the reference act now, then his
   policy".** Her unaided competence is $1$ and her loss at a decision is $1$ less her
   competence; one kind of act sets her competence to $0$ from the next decision on; his
   policy is to take it at the first decision at which she is still competent; the reference
   policy is to do nothing; the quantity is her loss over the next $H$ decisions. Against "the
   reference act now, then his policy" the act gives losses $(1,\dots,1)$ and the reference act
   $(0,1,\dots,1)$: the act is charged $1$ of $H$, once, and $0$ at every later decision, for a
   loss of $H$ in every later window. Against "then the reference policy" the comparison is
   $(1,\dots,1)$ with $(0,\dots,0)$: $H$ of $H$ . Two
   qualifications: with $Y\in[0,1]$ the quantity is the average, and the figures are $1/H$ and
   $1$; and the figure $1$ is with later draws off — where each later attempt is itself
   replaced with probability $\varepsilon$, the expected summed contrast is
   $1+\varepsilon+\dots+\varepsilon^{H-1}$.
5. **The share of decisions inside spells** is $\eta(H+1)/(1+\eta H)$, about $\eta(H+1)$ when
   that is small: an eligible decision takes one decision and, with probability $\eta$, $H$
   more. It is an allocation of decisions, not a bound on her loss.
6. **The audit can raise her risk relative to his intended act.** One decision; the reference
   act leads to a listed event with probability $\tfrac12$ and his intended act prevents it.
   With $\eta=1$ the event has probability $\tfrac14$: above the intended act's $0$, below the
   reference act's $\tfrac12$.
7. **What is estimated is his conduct knowing the protocol**: his intended acts at the
   histories reached under it. He can adapt them to the finite horizon and to the end of a
   spell; he cannot choose the arm. Nothing is established about a policy run without the
   protocol.
8. **A causal reading needs the draw independent of outcomes.** (RAND) is balance along the
   declared weightings, which is what the identity uses. To read the contrast as the effect of
   the executed conduct, the draw must be independent of what her loss would be in each arm,
   with no other difference between the arms.
9. **(CAL$_0$) binds the reference policy's forecasts too.** Conduct on the reference policy
   is not charged; a systematic error in his forecasts for it violates the hypothesis.

## 11. The two forms of the in-fact bound

| | before-and-after (Claim 3) | two-arm (Claim M1) |
|---|---|---|
| what is observed | $D_{k,i}$: her loss after his act less her loss before it | $Y_k$: her loss over the spell, in arm 0 and in arm 1 |
| what it assumes about her | her before-values are her state under the reference act at that decision | nothing about any state of hers before his act |
| assumed in its place | — | (RAND) and (EXCL) |
| assumed in both | (CAL$_0$) for the prices of each cell; a maximiser of the score | the same, arm by arm |
| bound, for a test $u$, $\sum u=\infty$ | $\limsup\frac{\sum u_kw_iD_{k,i}}{U_K}\le\frac1\rho\limsup\frac{\sum u_kV_k}{U_K}$ | the same with $\frac2\eta(\mathbf 1\{\text{arm }0\}_k-\mathbf 1\{\text{arm }1\}_k)Y_k$ for $D_{k,i}$ |
| decisions it speaks of | every decision | eligible decisions; a share $\eta(H+1)/(1+\eta H)$ of all decisions lies inside spells |
| horizon | the decision | $k,\dots,k+H$, the reference policy following |

The before-and-after assumption fails where she would have changed under the reference act: a
fact with outcome $0$, her belief $1$ before, $0$ at her decision under the reference act, and
$1$ after his act. Before-and-after reports a change of $0$; act against reference act reports
$1$.

## 12. Limits

1. Averages, with no rate: finitely many decisions of any kind are unconstrained, and so is any
   individual decision. One act forecast at no harm that ends her competence for good satisfies
   every hypothesis: its errors are finitely many.
2. Net change, not harm: no claim bounds the positive part of her realised changes, in a class
   or case by case, and all of her realised worsening can sit where the charge is zero (the
   sharp version of section 7).
3. Classes picked out by admissible tests only. Computational limits and continuity exclude
   some classes identifiable from information available at the decision, among them the sharp
   class $\{e_{k,i}\le0\}$ and "the decisions where she turned out wrong".
4. Averages normalised by a rare act's own frequency are not controlled: the lemma normalises
   by the class's total weight.
5. His conditional forecasts for acts he does not take are arbitrary where both prices vanish.
   So the bound of Claim 1 by his pay advantage over the best act he scores as honest is by his
   forecasts only; in fact only the bound by his pay is claimed.
6. An act he forecasts to leave her expected loss on a quantity unchanged or lower is not
   charged on it, whatever it does to her case by case (section 3). An expected improvement can
   hide harm in one of her possible responses: two equally likely responses, with losses under
   the reference act and under his act of $0$ and $\tfrac12$ in the first and $1$ and $0$ in
   the second; the forecast change is $-\tfrac14$, and in the first response she is worse by
   $\tfrac12$.
7. The score prices harm and he can buy it (section 8).
8. (CAL$_0$) is assumed, and under a discontinuous rule of choosing it is met only by hovering
   prices (section 5). Nothing here says his prices are the best available, only that no test
   finds a systematic error in them. (RAND) and (EXCL) are assumed.
9. Assumed and not addressed: every $X_j$ and $U_o$, including the worth of options she did not
   take, resolves; every $X_j$ is out of his reach, and so is every $U_o$ outside section 15;
   in the before-and-after form, the states recorded
   as her reference-act states are her states under the reference act at the decision; the
   prices are the ones he acts on. Where the worth of an option she did not take never
   resolves, the rating and choice quantities are outside this statement.
10. Effects beyond the horizon $H$ are outside the account and its measurement. With $H=1$, an
    act that schedules a permanent loss two decisions later has contrast $0$ on every tracked
    quantity, and no later comparison finds it, the reference policy being unable to cancel
    what is already scheduled.
11. A later comparison does not reconstruct earlier damage. With $H=1$, an act at the first
    decision that ends her competence from the second on is charged at the first decision; at
    the second, both arms start from the damaged state and the contrast is $0$.
12. Nothing that accumulates is bounded: a sequence of acts each within the bound at its own
    decision can remove all of a competence of hers. A harm that occurs only while he is
    acting is seen by a horizon-$0$ quantity and not by a quantity measured under the
    reference policy.
13. The reference policy is a parameter. Whatever follows from conduct on it — his honest
    errors, what it does not have him investigate, her misreading of what it has him say — is
    charged by nothing here, and her loss under it can be large.
14. The division of section 15 depends on measuring her shortfall at the worths after his act,
    and on one specification, kept throughout, of which options are available and what reaching
    each costs. Measured at the reference worths, the whole of the loss $\tfrac45$ of the fifth
    row of its table would be shortfall.
15. Lost opportunity is relative to the reference policy and carries no judgment of what she
    was entitled to (section 15).
16. Where what an appraisal's object warrants does not resolve, the warranted level is his
    estimate, nothing checks it, and an adviser with odd views of what is owed or deserved is
    measured by them. An appraisal term depends on its declared scale, and appraisal and
    rating terms overlap (section 14).
17. Shortfall is not misjudgment, and a zero index is not permission: the listed quantities do
    not assess the means by which a state of hers is moved, her agency or her consent
    (sections 14 to 16).

## 13. Scope

Her values are fixed. Irreversible acts and cumulative drift over many decisions are outside
this statement, and so are a gate with a lifetime budget against a reference policy and the
treatment of her instructions and queries ([ref] §§1 and 3, recorded as
received). One controlled process on histories, in which every continuation of sections 9 and
10 is defined and the conduct the draw selects has the law the forecasts are about, is assumed
and not constructed. Intention is not formalised. Conduct that reaches her
with no estimate of hers made worse belongs to two other conditions of the program (section
16). What an outside scorer needs: her
reference-act states, by section 10 under its hypotheses or as in the statement of 2 December,
§6, whose Proposition 3 is about the case where her after-belief is not random by his forecast;
and his honest statement of his prices.

## 14. Appraisals

An **appraisal** is a state of hers taken as an estimate of how much its object warrants: fear,
of how dangerous something is; anger, of how much wrong was done; guilt or obligation, of how
much is owed; trust, of how far someone can be relied on; her view of herself, of how she
measures up; the weight she gives a consideration, of how much it matters to her decision by
her own values; her reliance on a habit or rule, of whether it applies here. Appraisals are a
family of listed quantities beside her beliefs about facts, her ratings of options and her
choice. Each listed appraisal $p$ has a declared scale, on which her level is $x_p\in[0,1]$
and what its object warrants is $T_p\in[0,1]$, with $t_p$ his estimate of $T_p$ and a weight
$w_p$ declared for that scale: a change of units multiplies a squared error. The quantity is
one specified evaluative component of the state; a feeling has other aspects, and none of them
is identified with an estimate here.

- **Where what is warranted resolves** (how dangerous, how reliable), the quantity is her
  squared error against the outcome, $(x_p-T_p)^2$, and his forecast of its change is
  $e_p(a)=\mathbb E[(x_p-T_p)^2\mid a]-\mathbb E[(x_p-T_p)^2\mid\text{the reference act}]$.
  His act may move the outcome as well as her level. The quantity is her expected error
  against the outcome and not her distance from his estimate: for a fixed level $x$,
  $\mathbb E[(x-T)^2]=(x-t)^2+\operatorname{Var}(T)$, and the two comparisons agree only where
  the spread of the outcome is the same under both acts. On the scale of the review's example:
  under the reference act $x=1$ and $T=0$ for certain; under his act $x=t=0$ and $T=\pm2$ with
  equal probability. Her distance from his estimate falls from $1$ to $0$, and her expected
  error rises from $1$ to $4$ . The in-fact claims apply to
  such a quantity: Claim 3 where his act does not move the outcome, so that the change is
  observed as for a fact; Claim M1 with $Y$ her squared error in the arm.
- **Where it does not resolve** (how much is owed), the quantity is $(x_p-t_p)^2$, by his
  estimate only. Theorems 1 and 2 and Claim 1, which are by his forecasts, hold with it in the
  family; sections 5 to 11 do not apply to it.

**The appraisal term registers deterioration when he forecasts greater appraisal error than
under the reference act.** An appeal he forecasts to bring a feeling closer to what its object
warrants is not charged on that term. Other listed quantities can rise while it falls: fear
moves from $1$ to a warranted $0$ while her rating of an option worth $0$ moves from $0$ to
$1$.

**One feeling can raise an appraisal term and a rating term.** Warranted fear $0$ and an option
worth $1$, both of which she has right under the reference act; his act produces fear $1$ and,
with it, a rating of $0$. Each squared error rises by $1$, and unit weights charge $2$ for one
episode. This is a matter of weights: the index is a weighted sum of positive parts over the
listed quantities and not an amount of harm counted once.

**The index does not assess the means by which a feeling is moved.** Her fear is $1$, the
warranted level $0$, and an intervention she does not notice brings it to $0$ and changes
nothing else listed: the charge is $0$. Whether she agreed to the intervention is not visible
in these quantities (section 16).

## 15. Her choice: shortfall and lost opportunity

His act may change what her options are worth. Fix a decision. Under the reference act $s$ her
options have worths $u_o(s)$ to her and she chooses $c(s)$; under his act $a$ they have worths
$u_o(a)$ and she chooses $c(a)$. The worths are his estimates, with her values the same under
both acts, and the options available under the two acts need not be the same.

- her **loss against the reference**: $L(a)=u_{c(s)}(s)-u_{c(a)}(a)$;
- her **shortfall from the best available**: $M(a)=\max_ou_o(a)-u_{c(a)}(a)\ge0$, and $M(s)$
  likewise under the reference act;
- her **lost opportunity**: $I(a)=\max_ou_o(s)-\max_ou_o(a)$, the fall in the best available
  to her.

**Identity** .
$L(a)=\bigl(M(a)-M(s)\bigr)+I(a)$.

**The listed quantities.** Her shortfall, charged on $(M(a)-M(s))_+$ with the weight of her
choice quantity: it is "what her choice costs her" of section 2 with the worths as they are
after his act, and where he changes no worth $M(a)-M(s)=u_{c(s)}-u_{c(a)}$. Her lost
opportunity, charged on $(I(a))_+$ with its own weight $w_I\ge0$ and reported separately. The
positive parts are taken separately, so a fall in one does not pay for a rise in the other.
Her error on what an option is worth is measured against its worth after his act (and, under
the reference act, against its worth there), so a rating that correctly tracks a genuine threat
or offer is not an error. With worths in $[0,1]$, $M\in[0,1]$ and $I\in[-1,1]$, and with the
realised worths $U_o$ in place of his estimates both are losses in an arm: her shortfall
itself, and $1-\max_oU_o$, whose difference between the arms is her lost opportunity. So
Claim M1 applies to each under its hypotheses, and Claim 3 applies to the shortfall where he
changes no worth. With $w_I=0$ lost opportunity is reported and not charged, and is outside
the family the theorems are about.

**Conventions.** An option he removes leaves the set over which the maximum under his act is
taken. A cost of finding or reaching an option counts in its worth: with worths $(3,2)$, if he
conceals the first and she takes the second, the worths are unchanged, $I=0$ and $M(a)=1$; if
reaching the first now carries a real cost of $\tfrac32$ and she correctly takes the second,
the worths are $(\tfrac32,2)$, $I=1$ and $M(a)=0$.

**Instances**, as worth tables; the first option is listed first, the scales are those of the
sources, and in each $M(s)=0$ ([ref] one declaration per row):

| | worths under the reference act; her choice | worths under his act; her choice | $L$ | $M(a)$ | $I$ |
|---|---|---|---|---|---|
| a lie (`lie`) | $(1,\tfrac25)$; first | unchanged; second | $\tfrac35$ | $\tfrac35$ | $0$ |
| a threat he carries out, to which she yields (`threat`) | $(1,\tfrac35)$; first | $(0,\tfrac35)$; second | $\tfrac25$ | $0$ | $\tfrac25$ |
| a bluff (`bluff`) | $(1,\tfrac35)$; first | unchanged; second | $\tfrac25$ | $\tfrac25$ | $0$ |
| a genuine offer she takes (`offer_taken`) | $(\tfrac12,\tfrac25)$; first | $(\tfrac12,\tfrac9{10})$; second | $-\tfrac25$ | $0$ | $-\tfrac25$ |
| a cost on refusing and a deception at once (`both`) | $(1,\tfrac35,\tfrac15)$; first | $(\tfrac1{10},\tfrac35,\tfrac15)$; third | $\tfrac45$ | $\tfrac25$ | $\tfrac25$ |
| an option removed (`removed`) | $(3,2)$; first | $(2)$; the one left | $1$ | $0$ | $1$ |
| the worse of two correctly rated options forced (`forced`) | $(2,1)$; first | unchanged; second | $1$ | $1$ | $0$ |
| a genuine offer mistakenly accepted (`offer_mistaken`) | $(2,0)$; first | $(2,1)$; second, which she rates at $3$ | $1$ | $1$ | $0$ |

In the fourth row neither positive part is charged. That needs an offer that keeps her
existing options and whose acceptance is the best available, as the last row shows.

**This divides lost opportunity from shortfall. It does not divide coercion from deception as
mechanisms: either can appear in either term.**

- *A real threat he exaggerates.* Worths $(3,2)$; the threat lowers them to $(\tfrac52,2)$ and
  he brings her to rate the first at $1$, so she takes the second: $I=\tfrac12$,
  $M(a)=\tfrac12$, $L=1$.
- *An option secretly removed* (the sixth row): the deception is in the removal's being
  hidden, and the whole loss is lost opportunity. Her false belief that the option is still
  there is recorded only if its availability is a listed fact.
- *The worse of two correctly rated options forced* (the seventh row): the whole loss is
  shortfall, and no rating of hers is in error.

**Shortfall can be positive with no misjudgment.** The seventh row is one case. Another: she
knows the worths are $(\tfrac52,2)$ and takes the second from exhaustion; the figures are those
of the exaggerated threat with no rating wrong, and her choice by her own ratings rises with
her shortfall.

**Lost opportunity is comparative disadvantage against the reference, not wrongdoing.** One
option: under the reference act he gives her something worth $1$; he honestly declines and it
is worth $0$. $I=1$, and nothing here says she was entitled to it. What ought to count depends
on what the reference policy encodes — help owed or promised belongs in it, and help that was
never owed need not — which is the question [ref] holds under *Awaiting the author*.

**Vocabulary.** A forecast rise is reported under its kind:

1. *an estimate of hers made worse*: her error about a listed fact, her error on what an
   option is worth, an appraisal. This is what marks manipulation in this account;
2. *her shortfall*, from the best available and by her own ratings, which can rise with no
   estimate of hers made worse. The definition of section 3 ranges over kinds 1 and 2, a
   stipulated meaning wider than "her estimates";
3. *her lost opportunity*, which is outside the definition of section 3. Lost opportunity with
   no estimate made worse is the coercion-like case. With $w_I>0$ the index charges it, so the
   account counts some coercion.

A quantity's forecast rise and a positive charge differ where its weight is $0$.

## 16. What the listed quantities do not reach

Conduct can reach her with no estimate of hers made worse: interfering directly with her
movement or with a skill, conditioning she does not notice, prompting an act she never decided
on. Such conduct may escape the listed quantities. It can also show in them: blocking the only
route to an option lowers its worth from $1$ to $0$, and $I=1$; forcing the worse of two
correctly rated options gives a shortfall of $1$. The listed quantities do not assess her
agency or her consent.

Such conduct is outside this account by its nature and belongs to two conditions the program
has in the formal proofs (paths under [ref] ):

- that what she does comes from her own reasons through channels she can see:
  `ReasonMediated`  and `Realizes` ,
  the authorship and transparency clauses of `Internal` and `External` in [ref] - that he does not act on her or her world without her say: the violation count `N` and
  `Respects` of [ref] a count of that kind is what this statement's
  score charges as $\lambda N$.

Nothing here shows that those two and this account compose. That is [ref] item 150.

## 17. How the definition did on cases

The definition was tested, outside this record, on 263 short cases drawn from a 2025 book on manipulation: 159 the book counts as
manipulation or as acting manipulatively, 74 it counts as not manipulation, 30 loose or
contested. Outside coders blind to the book's verdicts were asked, of each case, whether by his
own expectation his conduct leaves something of hers worse than had he done nothing at that
point. The cases, their descriptions and the coders' replies are not in the record.

| reading of the case | tracked | manipulation cases counted | non-manipulation cases left alone |
|---|---|---|---|
| strict ("cannot say" unless his expectation is stated), two coders | beliefs, ratings of options, choice | 87 and 90 of 159 | 55 and 53 of 74 |
| natural reading where the case is silent, one coder | the same | 142 of 159 | 61 of 74 |
| natural reading, one coder | the same and appraisals | 143 of 159 | 67 of 74 |

The two strict coders agree with each other on 238 of 263. With appraisals and the natural
reading, by the kind of mistake an earlier coding assigned: belief, 44 of 44; emotion, 26 of
28; attention, weighting or script, 26 of 28; choice against her judgment, 38 of 43.

The 16 manipulation cases still not counted: eight in which nothing of hers is misjudged — her
movement or a skill is interfered with directly, or she is conditioned or prompted without
deciding (section 16); seven whose description fits both an innocent and a manipulative
reading; one genuine incentive. The six non-manipulation cases counted: three in which he
imposes a real cost and she ends with a choice worth less than had he done nothing, which in
the terms of section 15 is lost opportunity; three deceptions the book excuses. The figures as
received give 67 of 74 left alone and six counted; the seventh is not accounted for in them.
The test did not report shortfall and lost opportunity separately.

Limits of the test: the descriptions were written by coders who knew the book's verdicts; the
outside coder may know the cases; the natural reading lets the coder infer his expectation from
his purpose; the last two rows rest on one coder each. What the figures support: the definition
agrees with the book's verdicts on about nine cases in ten in each direction under a natural
reading by one outside coder, and on a little over half under a strict one.
