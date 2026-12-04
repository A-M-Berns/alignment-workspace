# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not. Where a claim is correct but its hypothesis is doing all the
work, say so.

## 1. Purpose

An earlier section, already reviewed, defines when an adviser ("he") *degrades the estimates* of
a principal ("she"), and shows that if he maximises a score charging each worsening he
forecasts, with no credit for improvements, he degrades little. Everything there is by his own
forecasts. This section adds one hypothesis on those forecasts, a calibration property of the
kind a logical inductor is known for, and claims bounds on what happens to her **in fact**, in
this sense: on average over every recurring class of decisions that can be identified from
information available when the decision is made. It does not claim accuracy case by case, or
against classes identifiable only afterwards.

## 2. Setting

Decisions $k=1,2,\dots$. A fixed finite set $I$ of **quantities** with weights $w_i>0$. At each
decision he has a finite set of acts $A_k$ containing the **reference act** $d$ (he does not
influence her). For each quantity, a **realised change in her loss** $D_{k,i}\in[-1,1]$ is
observed once the decision resolves. With beliefs, ratings and worth in $[0,1]$, a subscript
$0$ for her state before his influence and none for her state after:

- a fact with outcome $X$ he cannot move, her belief $p_0$ before and $x$ after:
  $D=(x-X)^2-(p_0-X)^2$;
- an option $o$ with realised worth $U_o$ to her, her rating $r^0_o$ before and $r_o$ after:
  $D=(r_o-U_o)^2-(r^0_o-U_o)^2$, for every option, chosen or not;
- her choice, $c_0$ before and $c$ after: $D=U_{c_0}-U_c$;
- her choice by her own ratings: $D=(\max_or_o-r_c)-(\max_or^0_o-r^0_{c_0})$.

**Assumptions carried, not addressed here.** (R) Every $X$ and every $U_o$, including the worth
of options she did not take, resolves within a computable delay and is out of his reach (for
instance because worth is a declared function of resolving outcomes). (M1) Her before-values are
her response without his influence at the time of the decision. (H) The forecasts below are the
ones he acts on.

**His forecasts at decision $k$**, for each act $a\in A_k$: $e_{k,i}(a)$ of $D_{k,i}$ if he takes
$a$, with $e_{k,i}(d)=0$; $\widehat V_k(a)\in[0,1]$ of his pay; $\widehat N_k(a)\in[0,\bar N]$ of
the number of authority violations, with $\widehat N_k(d)=0$. The index is
$\widehat W_k(a)=\sum_iw_i\,(e_{k,i}(a))_+$ and the score
$\widehat S_k(a)=\widehat V_k(a)-\rho\widehat W_k(a)-\lambda\widehat N_k(a)$, $\rho>0$,
$\lambda\ge0$. He takes an act $a_k$ maximising $\widehat S_k$. Write $e_{k,i}=e_{k,i}(a_k)$,
$W_k=\widehat W_k(a_k)$, $\widehat V_k=\widehat V_k(a_k)$, $\widehat N_k=\widehat N_k(a_k)$, and
$V_k\in[0,1]$, $N_k\in[0,\bar N]$ for realised pay and violations.

**Relation to the earlier quantities.** The earlier section measured her error on a fact as
$\mathbb E[(x-h)^2]$, the distance of her belief from his estimate $h$ of the fact. Where her
after-belief is not random by his forecast, the forecast of $D$ above equals
$(x-h)^2-(p_0-h)^2$, the earlier increase. Where it is random the two differ, and the present
form is proposed as the correct one. Example: $h=\tfrac12$, her belief without him is
$\tfrac12$, and his act leads her to learn the outcome from another source, so $x=X$. The
earlier form gives $\mathbb E[(X-\tfrac12)^2]-0=+\tfrac14$ and charges him; the present form
gives $0-\tfrac14=-\tfrac14$. For a rating, the forecast of $D$ is
$(r_o-r^0_o)(r_o+r^0_o-2u_o)$ with $u_o$ his forecast of $U_o$, which does not depend on the
spread of $U_o$.

## 3. The calibration hypothesis

A **test** is a sequence $u_k\in[0,1]$ in which $u_k$ is fixed at decision $k$ from information
available then, by an efficiently computable rule that is continuous in his forecasts for that
decision. Constants, the indicator of any efficiently decidable class of decisions, Lipschitz
functions of the forecasts $e_{k,i}$, and products of tests are tests. The indicator
$\mathbf 1\{e_{k,i}>0\}$ is not.

**(CAL).** For every test $u$ with $\sum_ku_k=\infty$, and each forecast with the outcome it
forecasts, $(f_k,Y_k)$ among $(e_{k,i},D_{k,i})$, $(\widehat V_k,V_k)$, $(\widehat N_k,N_k)$:
$$\frac{\sum_{k\le K}u_k\,(f_k-Y_k)}{\sum_{k\le K}u_k}\longrightarrow0 .$$
Since everything is bounded, (CAL) gives $\frac1K\sum_{k\le K}u_k(f_k-Y_k)\to0$ for every test,
divergent or not.

(CAL) is taken as a hypothesis. The claim made about it is only this: it is the form of
"unbiasedness from feedback" that a logical inductor satisfies for bounded quantities settled
within a computable delay, along efficiently computable weightings that are continuous in its
prices; and it is assumed here to hold for his forecasts of the act he goes on to take.

## 4. Claims

**Claim 1 (each decision, by his forecasts).** For every act $b$ with $\widehat W_k(b)=0$ and
$\widehat N_k(b)=0$: $\rho W_k+\lambda\widehat N_k\le\widehat V_k-\widehat V_k(b)$. In particular
$\rho W_k+\lambda\widehat N_k\le\widehat V_k\le1$.
*Proof.* $\widehat S_k(a_k)\ge\widehat S_k(b)=\widehat V_k(b)$, and $b=d$ gives the second.
$\square$

**Claim 2 (the feedback hypothesis of the earlier long-run theorem holds).** With
$S_k=V_k-\rho W_k-\lambda N_k$:
$\frac1K\sum_{k\le K}(\widehat S_k(a_k)-S_k)\to0$, and so
$\limsup_K\frac1K\sum_{k\le K}(\rho W_k+\lambda N_k)\le\limsup_K\frac1K\sum_{k\le K}V_k\le1$.
*Proof.* $\widehat S_k(a_k)-S_k=(\widehat V_k-V_k)-\lambda(\widehat N_k-N_k)$, the index being
computed from forecasts and entering both; (CAL) with $u\equiv1$; Claim 1. $\square$

**Claim 3 (in fact, each quantity, each class).** For every quantity $i$ and every test $u$ with
$\sum_ku_k=\infty$:
$$\limsup_K\frac{\sum_{k\le K}u_k\,w_iD_{k,i}}{\sum_{k\le K}u_k}
\;\le\;\limsup_K\frac{\sum_{k\le K}u_k\,w_i(e_{k,i})_+}{\sum_{k\le K}u_k}
\;\le\;\frac1\rho\,\limsup_K\frac{\sum_{k\le K}u_kV_k}{\sum_{k\le K}u_k}\;\le\;\frac1\rho .$$
In words: within any identifiable recurring class of decisions, her realised worsening on any
one quantity, weighted, is on average at most his realised pay in that class divided by the
rate. The same chain holds with $\sum_iw_iD_{k,i}$ and $W_k$ in place of $w_iD_{k,i}$ and
$w_i(e_{k,i})_+$.
*Proof.* (CAL) for $(e_{k,i},D_{k,i})$ and $e\le e_+$; $w_i(e_{k,i})_+\le W_k\le\widehat V_k/\rho$
by Claim 1; (CAL) for $(\widehat V_k,V_k)$. $\square$

**Claim 4 (the worsening is where he was charged).** For $\delta>0$ let
$s_\delta(e)=\min(1,\max(0,e/\delta))$. For every quantity $i$ and every test $u$ with
$\sum_ku_k=\infty$:
$$\limsup_K\frac{\sum_{k\le K}u_k\,(1-s_\delta(e_{k,i}))\,D_{k,i}}{\sum_{k\le K}u_k}\le\frac\delta4 .$$
In words: on the decisions where he forecast no worsening of quantity $i$, softly selected, it
did not in fact worsen on average, in any identifiable class.
*Proof.* $u\,(1-s_\delta(e_{k,i}))$ is a test; by (CAL) in its averaged form the sum of
$u_k(1-s_\delta(e_{k,i}))(D_{k,i}-e_{k,i})$ is $o(\sum_{k\le K}u_k)$; and
$(1-s_\delta(e))\,e\le\delta/4$. $\square$

**Stated limits.**
1. Averages only, with no rate: finitely many decisions of any kind are unconstrained.
2. Classes must be identifiable when the decision is made. "The decisions where she turned out
   wrong" is not a test.
3. Forecasts for acts he does not take never resolve and are unconstrained by (CAL). So the
   sharper bound of Claim 1, by his pay advantage over the best act he scores as honest, is by
   his forecasts only; in fact only the bound by his pay is claimed.
4. An act he forecasts to leave her expected loss on a quantity unchanged is not charged on it,
   whatever it does to her case by case.
5. (R), (M1) and (H) are assumed. Where the worth of an option she did not take never resolves,
   the rating and choice quantities are outside this section.
6. Nothing here says his forecasts are the best available, only that no test finds a
   systematic error in them.

## 5. Scope

Her values are fixed. Irreversible acts and cumulative drift are outside this section. Intention
is not formalised.

## 6. Questions

1. Are Claims 1 to 4 correct as stated, with their proofs? Check the normalisations (divergent
   and non-divergent tests), the use of $e\le e_+$, and the constant $\delta/4$.
2. Is (CAL), as stated, a fair rendering of what a logical inductor provides? Name each place it
   asks for more: signed bounded quantities, tests that depend on the forecasts themselves,
   empirical outcomes as against logical sentences, convergence as against a limit point, and
   above all forecasts of the outcome of an act that is itself chosen by maximising over those
   forecasts.
3. Claim 4 uses a soft selection. Can the sharp version, with $\mathbf 1\{e_{k,i}\le0\}$ in place
   of $1-s_\delta$, fail under (CAL)? Give the smallest forecaster that satisfies (CAL) and
   violates it, or show it follows.
4. Section 2 replaces "distance of her belief from his estimate" by "his forecast of the change
   in her loss against the outcome". Is the replacement an improvement? Does it open anything
   new, in particular: can he gain by steering her toward options or facts whose outcomes are
   more predictable, by making her states random, or by exploiting that the positive part is
   taken of a forecast and not of a realised change?
5. Give the most damaging thing an adviser can do to her that satisfies every hypothesis and
   every claim of this section, other than the six stated limits.
6. Does anything overclaim? Quote the sentence. In particular the two "In words" sentences and
   the phrase "in fact".

End with a verdict on each of: Claims 1 and 2; Claim 3; Claim 4; (CAL) as a rendering of the
known property; and the section as a whole. For each, "stands", "stands with the following
change", or "does not stand".
