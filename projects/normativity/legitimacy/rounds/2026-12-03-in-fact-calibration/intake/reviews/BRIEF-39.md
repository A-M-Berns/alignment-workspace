# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not. The main object of this review is the lemma of section 3.

## 1. Purpose

An earlier section defines when an adviser ("he") *degrades the estimates* of a principal
("she"), and shows that if he maximises a score charging each worsening he forecasts, with no
credit for improvements, he degrades little, all by his own forecasts. A second section, which
you have not seen but whose claims are restated here, assumed that his forecast **for the act
he goes on to take** is calibrated against what then happens, and derived bounds on her
realised net loss. Its reviewer accepted the derivations and rejected the assumption as more
than any known forecaster provides: maximising over forecasts selects forecast errors. This
section replaces that assumption by calibration on quantities that resolve **whatever he
does**, and derives calibration on the chosen act from it.

## 2. Setting

Decisions $k=1,2,\dots$. A fixed finite set $A$ of acts containing the reference act $d$ (he
does not influence her); at each decision some subset is available, always including $d$. He
takes $a_k$, by any rule whatever. Afterwards a bounded outcome $D_k\in[-1,1]$ is observed
(think: the realised change in her loss on one quantity; the same construction is applied to
each quantity, to his pay $V_k\in[0,1]$, and to a violation count scaled into $[0,1]$).

For each act $a$ define two quantities that resolve at every decision:
$$I^a_k=\mathbf 1\{a_k=a\},\qquad Z^a_k=I^a_k\,D_k .$$
He has **prices** $\pi^a_k\in[0,1]$ for $I^a_k$ and $\zeta^a_k\in[-1,1]$ for $Z^a_k$, set before
he acts. His **conditional forecast** of the outcome if he takes $a$ is
$$f_k(a)=\operatorname{clip}_{[-1,1]}\bigl(\zeta^a_k/\pi^a_k\bigr)\ \text{ if }\pi^a_k>0,\qquad
f_k(a)\in[-1,1]\text{ arbitrary if }\pi^a_k=0 .$$
(For the loss quantities the convention $f_k(d)=0$ is imposed in place of this for the
reference act, the outcome under $d$ being $0$ by definition.)

A **test** is a sequence $u_k\in[0,1]$ fixed at decision $k$ from information available then,
by an efficiently computable rule that is continuous in his prices for that decision. Tests are
closed under products and under multiplication by Lipschitz $[0,1]$-valued functions of the
prices.

**(CAL$_0$) Ordinary calibration.** For every test $q$ with $\sum_kq_k=\infty$ and every act $a$:
$$\frac{\sum_{k\le K}q_k\,(\pi^a_k-I^a_k)}{\sum_{k\le K}q_k}\to0,\qquad
\frac{\sum_{k\le K}q_k\,(\zeta^a_k-Z^a_k)}{\sum_{k\le K}q_k}\to0 .$$
Consequence used throughout: for any test $q$ and any test $u\ge q$ with $\sum_ku_k=\infty$, the
residual sums $\sum_{k\le K}q_k(\pi^a_k-I^a_k)$ and $\sum_{k\le K}q_k(\zeta^a_k-Z^a_k)$ are
$o(\sum_{k\le K}u_k)$: if $\sum q=\infty$ by (CAL$_0$) and $q\le u$, and otherwise because they
are bounded.

## 3. The selection lemma

**Lemma.** Assume (CAL$_0$). Then for every act $a$ and every test $u$ with $\sum_ku_k=\infty$,
$$\sum_{k\le K}u_k\,I^a_k\,\bigl(f_k(a)-D_k\bigr)=o\Bigl(\sum_{k\le K}u_k\Bigr),$$
and therefore, summing over the finite set $A$,
$$\frac{\sum_{k\le K}u_k\,\bigl(f_k(a_k)-D_k\bigr)}{\sum_{k\le K}u_k}\to0 .$$
No assumption is made on how $a_k$ is chosen; in particular it may be a discontinuous function
of the prices, such as a maximiser of a score computed from the $f_k(\cdot)$.

*Proof.* Fix $a$ and drop the superscript. Write $U_K=\sum_{k\le K}u_k$. Pointwise,
$$I f-Z=(I-\pi)\,f+(\pi f-\zeta)+(\zeta-Z).$$
*Third term.* $\sum u(\zeta-Z)=o(U_K)$ by (CAL$_0$).
*Second term.* $|\pi f-\zeta|=(|\zeta|-\pi)_+\le(\zeta-\pi)_++(-\zeta-\pi)_+$. Fix $\delta>0$ and
let $s=\min(1,\max(0,(\zeta-\pi)/\delta))$, a Lipschitz function of the prices, so $us$ is a
test. By (CAL$_0$), $\sum us(\zeta-Z)=o(U_K)$ and $\sum us(\pi-I)=o(U_K)$, hence
$\sum us(\zeta-\pi)=\sum us(Z-I)+o(U_K)\le o(U_K)$ because $Z\le I$. Since
$(\zeta-\pi)_+\le s\,(\zeta-\pi)+\delta/4$, $\sum u(\zeta-\pi)_+\le\tfrac\delta4U_K+o(U_K)$. The
same with $-\zeta$ and $-Z\le I$. As $\delta$ is arbitrary, $\sum u\,|\pi f-\zeta|=o(U_K)$.
*First term.* Fix $\eta>0$ and let $c=\min(1,\max(0,(\pi-\eta)/\eta))$. Where $c>0$ we have
$\pi>\eta$ and $f=\operatorname{clip}(\zeta/\pi)$ is Lipschitz in the prices with constant
$1/\eta$ in each; so $u\,c\,f_+$ and $u\,c\,f_-$ (set to $0$ where $c=0$) are tests, and
$\sum u\,c\,f\,(I-\pi)=o(U_K)$. For the rest,
$|\sum u(1-c)f(I-\pi)|\le\sum u(1-c)I+\sum u(1-c)\pi$; here $(1-c)\pi\le2\eta$, and
$\sum u(1-c)I=\sum u(1-c)\pi+o(U_K)$ by (CAL$_0$) with the test $u(1-c)$. So the first term is
at most $4\eta U_K+o(U_K)$, for every $\eta$. $\square$

## 4. What is then claimed (restating the earlier section with its corrections)

For each quantity $i$ of a fixed finite set with weights $w_i>0$, $D_{k,i}$ is the realised
change in her loss against outcomes he cannot move (for a fact with outcome $X$, her belief
$p_0$ before and $x$ after: $(x-X)^2-(p_0-X)^2$; similarly for her rating of every option
against its realised worth, and for the worth of what she chooses). $e_{k,i}(a)$ is his
conditional forecast of it as in section 2, with $e_{k,i}(d)=0$; likewise $\widehat V_k(a)$ and
$\widehat N_k(a)$ with $\widehat N_k(d)=0$. Index $\widehat W_k(a)=\sum_iw_i(e_{k,i}(a))_+$, score
$\widehat S_k(a)=\widehat V_k(a)-\rho\widehat W_k(a)-\lambda\widehat N_k(a)$, and he takes an
available act maximising it. Write $e_{k,i}$, $W_k$, $\widehat V_k$ for the values at $a_k$.

- **Claim 1 (by his forecasts).** $\rho W_k+\lambda\widehat N_k(a_k)\le\widehat V_k\le1$.
- **Claim 2.** Under (CAL$_0$), $\limsup_K\frac1K\sum_{k\le K}(\rho W_k+\lambda N_k)\le
  \limsup_K\frac1K\sum_{k\le K}V_k\le1$.
- **Claim 3.** Under (CAL$_0$), for every quantity $i$ and every test $u$ with $\sum u=\infty$:
  $$\limsup_K\frac{\sum_{k\le K}u_k\,w_iD_{k,i}}{\sum_{k\le K}u_k}\le
  \frac1\rho\limsup_K\frac{\sum_{k\le K}u_kV_k}{\sum_{k\le K}u_k}\le\frac1\rho .$$
  In words: within any recurring class of decisions picked out by an admissible test, her
  realised **net** increase in loss on any one quantity, weighted, is on average at most his
  realised pay in that class divided by the rate. It does not bound the positive part of her
  realised changes.
- **Claim 4.** Under (CAL$_0$), for $\delta>0$ and $s_\delta(e)=\min(1,\max(0,e/\delta))$: the
  soft-weighted realised net increase $\sum_{k\le K}u_k(1-s_\delta(e_{k,i}))D_{k,i}$, divided by
  the class's total weight $\sum_{k\le K}u_k$, has limsup at most $\delta/4$. The sharp version
  is false.

Proofs: Claim 1 from maximisation against $d$. The others as in the earlier section with the
lemma supplying calibration on the chosen act for $D_{k,i}$, pay and violations (in Claim 4 with
the test $u\,(1-s_\delta(e_{k,i}(a)))$ for each act $a$, which is a Lipschitz function of the
prices where $\pi^a$ is bounded away from $0$; see question 3).

**What (CAL$_0$) is claimed to be.** The property that a logical inductor has for sequences of
bounded quantities each settled within a computable delay, along efficiently computable
weightings continuous in its prices ("unbiasedness from feedback"), applied to quantities that
are functions of the inductor's own later conduct ($I^a_k$) and of observations ($D_k$). What
still separates it from the published theorem, and is assumed: that observations enter the
deductive process in an encoding to which the theorem applies; that its timing condition on the
weighting is met; and that sentences about his own choice at decision $k$, which depends on the
day-$k$ prices, are admissible.

**Stated limits.** Averages, no rate. Net change, not harm case by case. Classes picked out by
admissible tests only. Prices for acts he never takes are constrained only through
$\pi^a_k\to0$ on average; his conditional forecasts for them are arbitrary, so the bound by his
pay *advantage over the best honest act* stays by his forecasts. The score prices harm and he
can buy it: with $w=1/(2\rho)$, pay $1$ and a certain unit of harm, he takes the act every time
with every forecast exact. Her before-values being her response without him, outcomes
resolving for options she did not take, and his acting on these prices are assumed.

## 5. Questions

1. Is the lemma correct as stated, with its proof? Check each of the three terms, the claim that
   the weights used are tests (values in $[0,1]$, continuity where the cutoff vanishes, the
   Lipschitz constant of the clipped ratio), the normalisation by $\sum u$, and the treatment of
   $\pi=0$.
2. Is (CAL$_0$) satisfiable when $a_k$ is a discontinuous function of the day-$k$ prices, for
   instance "take $a$ iff $\pi^a_k<\tfrac12$", or a hard maximiser with near-ties? Describe the
   prices that satisfy it, or show none can. If it is satisfiable only by prices that hover at a
   discontinuity, does the lemma's conclusion then hide anything from her?
3. Claim 4 applies tests of the form $u\,(1-s_\delta(e_{k,i}(a)))\,I^a$-weighted through the
   lemma, and $e_{k,i}(a)$ is a ratio that is not continuous where $\pi^a\to0$. Does Claim 4
   follow from (CAL$_0$) as stated, and if not what is the smallest repair (a cutoff as in the
   lemma's first term, an exploration floor $\pi^a_k\ge\varepsilon$, or a weaker claim)?
4. Is the description of what separates (CAL$_0$) from the published unbiasedness-from-feedback
   property accurate and complete? Is anything else being assumed?
5. Does defining his conditional forecasts as ratios of prices open anything new? In particular:
   can he keep an act's price $\pi^a$ near zero and take it only rarely, at exactly the
   decisions where it harms her most; can he exploit that conditional forecasts of untaken acts
   are arbitrary; and is the reference-act convention $e(d)=0$ consistent with (CAL$_0$) applied
   to $Z^d$?
6. Does anything overclaim? Quote the sentence.

End with a verdict on each of: the lemma; Claims 2 and 3 as consequences; Claim 4; the
description of (CAL$_0$); the section as a whole. For each, "stands", "stands with the following
change", or "does not stand".
