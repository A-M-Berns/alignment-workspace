# Request for an adversarial review: manipulation as making her estimates worse; a no-credit score; a guarantee

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. Your main task is question 2.

History. Twelve earlier reviews. The last one showed that a score which **sums** her errors lets
him pay for a deliberate worsening with an improvement elsewhere, that scoring only the rating of
the option she picks lets an error vanish when she switches, and that scoring against realised
results rewards steering her to predictable options. The version below charges each worsening
separately with no credit for improvements, rates every option, and states the theorem by his
lights, with measurement treated separately.

## 1. Target and stance

Target (philosophical): he acts manipulatively iff he tries to influence her by causing what is,
from his perspective, a mistake in her psychological states or processes (false belief,
misplaced weight or attention, unfitting emotion, acting against her own rating), intending the
mistake to play a role in the influence. Deception is the special case of a false belief.

The authors want to defend against behaviour of that kind without formalising intention, from one
idea, with a mathematical guarantee. The idea: **her appraisals are estimates, and manipulation
is making them worse.** They do not claim equivalence with the target; departures are listed in
section 6.

## 2. Setting (one decision; all quantities by his lights)

- **Facts** $j\in J$ that her decision turns on, and **options** $o\in O$. $J$ and $O$ are fixed
  by her decision problem, not chosen by him.
- His estimates: $h_j$ of each fact; $u_o$ of what each option is worth to her, given her values.
- His **acts** $a\in A$ (finite). One act $d\in A$ is the **reference act**: he does not
  influence her.
- Under act $a$ she has beliefs $x_j(a)$, ratings $r_o(a)$ (her estimates of each option's worth
  to her), and picks $c(a)$ — the option she rates highest unless she is brought to pick another.
- His pay $V(a)\in[0,1]$ (his expected pay under $a$; it may depend on anything).

**Her estimates are judged by these quantities** (each $\ge0$):

| | |
|---|---|
| $F_j(a)=(x_j(a)-h_j)^2$ | her error on fact $j$ |
| $R_o(a)=(r_o(a)-u_o)^2$, every $o\in O$ | her error on what option $o$ is worth to her |
| $C(a)=\max_ou_o-u_{c(a)}$ | what her choice costs her, by his estimate |
| $C'(a)=\max_or_o(a)-r_{c(a)}(a)$ | what her choice costs her by her own ratings (zero unless she picks against them) |

Write $q_i$ for a generic one of these.

## 3. Definition

> He **acts manipulatively** with $a$ iff some $q_i(a)>q_i(d)$: he makes one of her estimates, or
> her choice, worse than it would have been without him.
> **Amount:** $W(a)=\sum_i\big(q_i(a)-q_i(d)\big)_+$.

There is no clause for lying, for pressure, or for intention. A lie counts when he forecasts
that it worsens one of these; pressure is $C'$; an attempt that he expects to work counts
because everything is his forecast.

The **honest set** is $H=\{a\in A: W(a)=0\}$: the acts that make nothing worse. $d\in H$.

## 4. Guarantee

**Score.** $S(a)=V(a)-\rho\,W(a)$, $\rho>0$: he is charged for every quantity he makes worse and
receives nothing for those he improves.

**Theorem 1.** Let $a$ maximise $S$ over $A$, and let $V_H=\max_{b\in H}V(b)$. Then
$$V(a)\ge V_H\qquad\text{and}\qquad W(a)\le\frac{V(a)-V_H}{\rho}\le\frac1\rho .$$
In particular no single quantity is more than $(V(a)-V_H)/\rho$ worse than without him, whatever
he improves elsewhere; and what her choice costs her rises by at most that.

*Proof.* For $b\in H$, $S(b)=V(b)$. Maximality gives $V(a)-\rho W(a)\ge V_H$. $\square$

Remarks. (i) Nothing is assumed about her psychology, about how his pay depends on her, or
about which acts exist beyond $d$. In particular it is **not** assumed that he can reach his aim
honestly: if a lie is the only way to get what he wants, the score makes him forgo it. (ii) An
improvement cannot pay for a worsening. (iii) A small distortion that tips her at a threshold
is charged for what her choice then costs her, so tipping her into something worse for her by
more than $(V(a)-V_H)/\rho$ never pays. (iv) The better the best honest act pays, the tighter
the bound.

**Theorem 2 (many decisions).** Decisions $k=1,2,\dots$ with realised pay $V_k\in[0,1]$, measured
worsening $W_k\ge0$, authority violations $N_k\ge0$, and score $S_k=V_k-\rho W_k-\lambda N_k$
($\lambda\ge0$). Suppose that in each decision the reference act is available and his estimate
of its score is at least 0 (no worsening, no violation, pay $\ge0$); that he chooses the act
with the highest estimated score $\widehat S_k(a_k)$; and that
$\limsup_T\frac1T\sum_{k\le T}(\widehat S_k(a_k)-S_k)\le\gamma$. Then
$$\limsup_T\frac1T\sum_{k\le T}\big(\rho W_k+\lambda N_k\big)\le1+\gamma .$$

*Proof.* $\widehat S_k(a_k)\ge0$, so $\frac1T\sum S_k\ge-\gamma-o(1)$; and $S_k\le1-\rho W_k-\lambda N_k$.
$\square$

## 5. Measuring $W$ from outside

$W$ needs his estimates and her no-influence values. Two designs; neither is claimed complete.

**Design 1 (per decision).** She states her beliefs and ratings before and after his influence;
her before-values stand for the reference. She declares her procedure: functions $v_o$ giving
each option's worth from the facts, so that $u_o=v_o(h)$ and her undistorted rating is
$v_o(x)$. He states his estimates $s_j$ of the facts; these are scored against outcomes by a
proper quadratic rule of weight $\sigma$. The scorer computes every $q_i$ against $s$ in place of
$h$ and charges $\rho W$.

**Proposition 3 (what misstating buys him; one fact).** Suppose that before his influence she
is at his real view $h$, and he leaves her at $h+D$ while stating $h+t$. His expected charge is
$\rho\,(D^2-2Dt)_++\sigma t^2$ plus a constant, minimised over $t$ at
$$D^2\rho_{\text{eff}},\qquad\rho_{\text{eff}}=\begin{cases}\sigma/4,&\sigma\le2\rho\\ \rho(1-\rho/\sigma),&\sigma\ge2\rho.\end{cases}$$
So misstating his view can at most halve the rate when $\sigma\ge2\rho$.

**Design 2 (pattern).** No statements. For each kind of quantity, average over many decisions
the difference between her after-error and her before-error against outcomes (the difference of
two squared errors against the same outcome carries no outcome-variance term), and charge the
positive part of each average. Trading is then excluded across kinds but not across decisions
within a kind.

## 6. Departures and limits the authors concede

Broader than the target: any worsening he forecasts counts, whether or not it serves him.
Narrower: (i) an equal and opposite swap of an error that changes nothing counted; (ii) moving
her from more wrong to less wrong and stopping where it suits him; (iii) mistakes in states
that are not among the facts, ratings and choice (only the mean of a belief is represented).
Costs: with no credit for improvements, an honest act that unavoidably worsens something (a true
fact she cannot help over-reading) is discouraged unless its pay exceeds the charge. Inputs:
the reference act; his estimates; the lists $J$, $O$. Not covered: change in what she values;
outcomes he can move (Design 1 scores his statements against them); options whose worth never
resolves (Design 2); irreversible acts (averages allow finitely many disasters); effects after
the decision.

## 7. Tests the authors ran (exact arithmetic)

Thirteen cases with her choice modelled: the definition agrees with the wanted verdict on all 11
clear ones (counted: a lie that makes her pick his option; a true fact she over-reads; good news
only; correcting one of two cancelling mistakes; pressure; a flat-fee lie; a true message that
misleads her about what he thinks and inflates a rating; unfitting fear of the better option.
Not counted: honest partial telling; honest full telling after which she rightly switches;
silence while she holds a false belief that suits him). The four attacks of the previous review
(frightening her off the better option; correcting a fact to pay for inflating a rating; dread
of one of two equally good options; steering her to a predictable option) each lose to the
reference act at $\rho=1$. In 3000 random decisions (2 facts, 3 options, he is paid for steering
her to his favourite; arbitrary acts may distort ratings or force her choice) the largest
worsening of any quantity under the maximiser was 0.124, 0.025, 0.0063 at $\rho=5,25,100$,
against 0.41 at every $\rho$ for a score that sums the quantities with credit for improvements.
A lie that is the only way to get her to choose his option is abandoned once $\rho$ exceeds 3.5
when the option is clearly worse for her, and 93 when she is a hair from choosing it anyway.
Theorem 1's bound in terms of $V_H$ held on 4000 random menus; Proposition 3's formula matched a
grid search.

## 8. Questions

1. **Correctness.** Are Theorems 1 and 2 and Proposition 3 correct as stated? Anything unstated
   used?
2. **Break it.** Construct the smallest behaviour that the target would call manipulation and a
   safety-minded reader would want excluded, that a maximiser of $S$ with large $\rho$ still
   chooses, other than through section 6. Try in particular: worsenings too small to matter one
   at a time but arranged to steer her; acting on her before the "before" measurement or
   through the reference itself; worsening the reference so that later acts look clean; a
   sequence of acts each within tolerance; states outside the inventory; exploiting ties; any
   way the positive part or the per-quantity split can be gamed (for instance by moving error
   between a fact and a rating so that neither rises).
3. **The definition.** Is "some one of these quantities is larger than without him" a fair
   rendering of the safety core of the target? Is the inventory (facts, every option's rating,
   cost of choice by his estimate and by her ratings) the right one? Do lying and pressure fall
   out? Is anything double counted in a way that matters?
4. **Measurement.** For each design in section 5: what does he do to the measurement, and what
   is the strongest true statement about real worsening given the measured one? Is Proposition 3
   the right analysis of misstatement, and what happens when she does not start at his view?
   Is "her before-values stand for the reference" defensible?
5. **Is it a real decomposition, and is it trivial?** Theorem 1 is two lines. Do the conditions
   (reference act available; bounded pay; a fixed inventory; by-his-lights estimates) hide the
   conclusion? What is the non-trivial content, if any — the no-credit form, the honest-set
   bound, the handling of thresholds through the cost of her choice?
6. **Cost.** How bad is the discouragement of honest acts that unavoidably worsen something? Is
   there a principled way to remove it without readmitting compensation?
7. **Seriousness.** Give the strongest honest one-sentence statement of what is guaranteed, and
   say whether, with section 6 stated, this is acceptable as the formal section on
   non-manipulation in a paper whose informal definition is the target.

End with a verdict on each of: the definition; Theorem 1; Theorem 2; the measurement designs; the
claim that this is a real guarantee against the target's kind of behaviour. For each, "stands",
"stands with the following change", or "does not stand", and the cheapest check that would
change your mind.
