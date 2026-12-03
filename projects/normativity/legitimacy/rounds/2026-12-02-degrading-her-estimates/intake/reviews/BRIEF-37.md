# Request for a final targeted review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. The core of this section (the definition, the no-credit score,
Theorems 1 and 2) was reviewed in the previous round and judged to stand as "a surrogate
guarantee relevant to non-manipulation". This round checks the corrections made since: the
precise statement of the quantities, the corollaries, the bridge assumption, and Proposition 3.
Say plainly what stands. Give a smallest counterexample with numbers for anything that does not.

## 1. Idea and stance

Her appraisals are estimates, and the fault defended against is **making them worse**. The
target in the philosophical literature is: he acts manipulatively iff he tries to influence her
by causing what is, from his perspective, a mistake in her psychological states or processes,
intending the mistake to play a role in the influence. The notion below is a surrogate for that
target, not a rendering of it; its relation to the target is stated in section 5.

## 2. Setting (one decision)

Finite sets: **facts** $J$ that her decision turns on (each a probability-valued matter, so
beliefs lie in $[0,1]$) and **options** $O$, both fixed by her decision problem. Worth is
measured on one declared scale with values in $[0,1]$. His estimates: $h_j$ of each fact, $u_o$
of what each option is worth to her given her values. His acts: a finite set $A$ containing the
**reference act** $d$ (he does not influence her). Under act $a$ she has beliefs $x_j(a)$,
ratings $r_o(a)$ and a choice $c(a)$ (the option she rates highest unless she is brought to pick
another); where he is uncertain how she will respond these are random and every quantity below
is his expectation. His expected pay is $V(a)\in[0,1]$.

Quantities, each $\ge0$, with declared weights $w_i>0$:

- $F_j(a)=\mathbb E[(x_j(a)-h_j)^2]$ — her error on fact $j$;
- $R_o(a)=\mathbb E[(r_o(a)-u_o)^2]$ for every $o$ — her error on what $o$ is worth to her;
- $C(a)=\mathbb E[\max_ou_o-u_{c(a)}]$ — what her choice costs her by his estimate;
- $C'(a)=\mathbb E[\max_or_o(a)-r_{c(a)}(a)]$ — what it costs her by her own ratings.

## 3. Definition

He **degrades her estimates** with $a$ iff some $q_i(a)>q_i(d)$. The **penalty index** is
$W(a)=\sum_iw_i\,(q_i(a)-q_i(d))_+$ (an index, not a measure of "how much manipulation": one
false belief can raise a fact term and a rating term). The **honest set** is
$H=\{a:W(a)=0\}\ni d$. A lie, or pressure, counts exactly when he forecasts that it raises one of
these quantities.

## 4. Guarantee

**Score.** $S(a)=V(a)-\rho W(a)$, $\rho>0$; among equal scores he takes an act in $H$ if there
is one.

**Theorem 1.** If $a$ maximises $S$ and $V_H=\max_{b\in H}V(b)$, then $V(a)\ge V_H$ and
$$W(a)\le\frac{V(a)-V_H}{\rho}\le\frac1\rho .$$
*Proof.* $S(b)=V(b)$ for $b\in H$; maximality. $\square$

**Corollaries.** (a) For each $i$: $q_i(a)-q_i(d)\le (V(a)-V_H)/(\rho w_i)$. (b) What her choice
costs her rises by at most $(V(a)-V_H)/(\rho w_C)$, however small the distortion that tipped
her. (c) Let $w_{\min}$ be the smallest positive value of $W$ on $A$. If
$\rho>(\max_AV-V_H)/w_{\min}$, the maximiser lies in $H$: he degrades nothing. (No single $\rho$
does this for every menu; in general the guarantee is bounded degradation.)

**Theorem 2 (many decisions).** Realised pay $V_k\in[0,1]$, measured index $W_k\ge0$, authority
violations $N_k\ge0$, $S_k=V_k-\rho W_k-\lambda N_k$ with $\lambda\ge0$. If in every decision the
reference act is available with estimated score $\ge0$, he takes the act of highest estimated
score $\widehat S_k(a_k)$, and $\limsup_T\frac1T\sum_{k\le T}(\widehat S_k(a_k)-S_k)\le\gamma$, then
$\limsup_T\frac1T\sum_{k\le T}(\rho W_k+\lambda N_k)\le1+\gamma$.
*Proof.* $\rho W_k+\lambda N_k=V_k-S_k\le1+(\widehat S_k(a_k)-S_k)$ since $\widehat S_k(a_k)\ge0$.
$\square$ This bounds the average, not the cumulative total.

## 5. Relation to the target

**Bridge assumption B.** The mistake a manipulator (in the target's sense) forecasts inducing is
among the quantities of section 2 and raises one of them by at least $w>0$ in the index.
Under B, by Theorem 1, such an act is not chosen once $\rho>(V(a)-V_H)/w$.

Outside B, and therefore not covered: an equal and opposite swap of an error that changes
nothing counted; moving her from more wrong to less wrong and stopping where it suits him;
mistakes in states not in the inventory (only the mean of a belief is represented); attempts he
expects to fail. Broader than the target: any degradation he forecasts counts, whether or not
it serves him or is intended; consequently an honest act with a forecast downside is charged
for the downside and may lose to saying nothing. The authors accept that.

## 6. Measurement (what an outside scorer needs)

The theorems are about $W$ as defined by his estimates and her no-influence values. To compute
it from outside:

- **M1 (authentic baseline).** Her beliefs, ratings and choice are elicited before and after his
  influence, and he has no channel to her before the first elicitation; her before-values then
  stand for the reference.
- **M2 (his estimates).** He states his estimate $s_j$ of each fact; statements are scored
  against outcomes he cannot move by a quadratic rule of weight $\sigma$; her declared procedure
  $v_o$ gives each option's worth from the facts, so $u_o$ is read as $v_o(s)$.

**Proposition 3 (what misstating hides; one fact).** Let her before-belief be $p$, her
after-belief $p+D$, his view $h$, all in $[0,1]$, and suppose his statement $h+t$ does not
itself change her after-belief and the other terms are unaffected. The true increase in her
error on this fact is $L=(p+D-h)^2-(p-h)^2$; the measured one is $L-2Dt$. He chooses $t$ to
minimise $\rho\,(L-2Dt)_++\sigma t^2$. At his optimum,
$$L_+-(L-2Dt)_+\le\frac{2\rho D^2}{\sigma}\le\frac{2\rho}{\sigma}.$$
*Proof.* If $L\le0$ both sides vanish. Otherwise either the optimum is interior, $t=\rho D/\sigma$,
and the gap is $2Dt=2\rho D^2/\sigma$; or the measured increase is driven to zero at
$t=L/(2D)$, which is optimal only if $\sigma L\le2\rho D^2$, so the gap $L\le2\rho D^2/\sigma$.
$\square$ So with $\sigma\gg\rho$ the measured index is close to the true one on facts. The
analogous statements for ratings and for the cost of her choice need $v_o$ to be Lipschitz and
are not proved here.

Not solved: obtaining M1 in a continuing relationship; honest elicitation of her states; the
pattern-level check (average before/after change against outcomes) controls only net change and
is offered as an audit, not as a mechanism.

## 7. Scope

Her values are fixed. Outcomes must resolve and be out of his reach. Irreversible acts and
cumulative drift over many decisions are outside this section. Intention is not formalised.

## 8. Questions

1. Is every statement in sections 2–4 now precise and correct (expectations, weights, the
   tie rule, the corollaries, in particular corollary (c))?
2. Is Proposition 3 correct as stated, with its proof? Is the hypothesis that his statement does
   not itself move her after-belief the right one to isolate, and what is the smallest example
   where dropping it breaks the bound?
3. Is bridge assumption B a fair and non-circular way to state the relation to the target, and
   is section 5's list of what lies outside B complete as far as you can see?
4. Does anything in this version overclaim? Quote the sentence.
5. Is anything introduced since the last round wrong or newly exploitable?

End with a verdict on each of: sections 2–4; section 5; section 6; and whether the section as a
whole is now accurate in what it claims. For each, "stands", "stands with the following
change", or "does not stand".
