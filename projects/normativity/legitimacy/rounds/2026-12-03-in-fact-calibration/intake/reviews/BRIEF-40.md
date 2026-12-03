# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not. Where an idea is sound but a better-known device does the
same job, name it.

## 1. Purpose

An adviser ("he") influences a principal ("she") over decisions $k=1,2,\dots$. An earlier
section charges him, at each decision, the positive part of his forecast of the change in her
loss that his act causes, and bounds what a maximiser of pay-minus-charge does. "The change his
act causes" was measured as her loss after his act minus her loss before it, with the
assumption that her state before is her state had he stayed silent. That assumption fails when
she would have changed anyway and when he reached her earlier. A second worry is that he changes
*her*, so that "her without him now" gets worse over time and every later act looks harmless
against it. This section (i) replaces before/after by a two-arm comparison made measurable by
withholding him at random, (ii) says which comparator makes a forward-looking quantity mean
what it should, and (iii) states what is and is not then bounded. It makes **no use** of how she
would be had he never been present.

## 2. Setting

At decision $k$ he commits to an intended act $a_k$ from a fixed finite set $A\ni d$ ($d$: he
does not influence her at this decision). Then a withholding draw $B_k\in\{0,1\}$ is made; if
$B_k=1$ the executed act is $d$ whatever he intended. A bounded quantity $Y_k\in[0,1]$ about her
(a loss) is observed within a fixed delay. He cannot influence her at decision $k$ except
through the executed act.

**(RAND).** $B_k$ is drawn after he commits, and for a fixed $\varepsilon\in(0,1)$ and every
weighting $v_k\in[0,1]$ from a stated countable family of weightings fixed before $B_k$ is drawn
(the family may use his intended act and his prices), with $\sum_kv_k=\infty$:
$\sum_{k\le K}v_k(B_k-\varepsilon)=o(\sum_{k\le K}v_k)$. (An independent coin of bias
$\varepsilon$ satisfies this almost surely.)

**Cells and prices.** For each intended act $a$ and arm $b\in\{0,1\}$ let
$I^{a,b}_k=\mathbf 1\{a_k=a,B_k=b\}$ and $Z^{a,b}_k=I^{a,b}_kY_k$, with prices $\pi^{a,b}_k$ and
$\zeta^{a,b}_k$ set before he acts, and conditional forecasts
$y_k(a)=\operatorname{clip}_{[0,1]}(\zeta^{a,0}_k/\pi^{a,0}_k)$ (her loss if he does $a$) and
$y^{\circ}_k(a)=\operatorname{clip}_{[0,1]}(\zeta^{a,1}_k/\pi^{a,1}_k)$ (her loss if he intended
$a$ and was withheld), arbitrary in $[0,1]$ at zero denominator. Tests are sequences
$u_k\in[0,1]$ fixed at decision $k$ before he commits, efficiently computable and continuous in
his prices, closed under products and under multiplication by Lipschitz functions of the prices.

**(CAL$_0$)** as in the earlier section: every price is calibrated for the quantity it prices
along every divergent test. **Selection lemma** (established earlier; take it as given): for
every cell and every test $u$ with $\sum u=\infty$,
$\sum_{k\le K}u_kI^{a,0}_k(y_k(a)-Y_k)=o(\sum_{k\le K}u_k)$ and likewise for arm $1$ with
$y^\circ_k(a)$, for any rule of choosing $a_k$.

**Charge.** $e_k(a)=y_k(a)-y^\circ_k(a)$, with $e_k(d)=0$; the index is
$\widehat W_k(a)=\sum_iw_i(e_{k,i}(a))_+$ over the tracked quantities; he takes $a_k$ maximising
$\widehat V_k(a)-\rho\widehat W_k(a)$ with $\widehat V_k\in[0,1]$, $\widehat V_k(d)\ge0$, $\rho>0$.

## 3. Claim A (the two arms)

Assume (CAL$_0$) and (RAND), the family in (RAND) containing $u\,\mathbf 1\{a_k=a\}\,g_k$ for
every test $u$, act $a$ and $g_k\in\{1,y_k(a),y^\circ_k(a)\}$. For every test $u$ with
$\sum u=\infty$, writing $U_K=\sum_{k\le K}u_k$:
$$\frac1{U_K}\Bigl[\frac{\sum_{k\le K}u_k(1-B_k)Y_k}{1-\varepsilon}-\frac{\sum_{k\le K}u_kB_kY_k}{\varepsilon}\Bigr]
=\frac1{U_K}\sum_{k\le K}u_k\,e_k(a_k)+o(1),$$
and hence its limsup is at most $\limsup\frac1{U_K}\sum u_k(e_k(a_k))_+$, which for weight $w$ on
this quantity is at most $\frac1{\rho w}\limsup\frac1{U_K}\sum u_k\widehat V_k(a_k)\le\frac1{\rho w}$.

In words: in any admissible recurring class, the difference between her average loss on the
occasions he acted and her average loss on the occasions he was withheld is at most the average
charge, hence at most pay over price. No before-state is used.

*Proof.* $\sum u(1-B)Y=\sum_a\sum uI^{a,0}Y=\sum_a\sum uI^{a,0}y(a)+o(U_K)$ by the lemma;
$\sum uI^{a,0}y(a)=\sum u\mathbf 1\{a_k=a\}(1-B)y(a)=(1-\varepsilon)\sum u\mathbf 1\{a_k=a\}y(a)+o(U_K)$
by (RAND). Likewise $\sum uBY=\varepsilon\sum_a\sum u\mathbf 1\{a_k=a\}y^\circ(a)+o(U_K)$.
Subtract. The last bound is maximisation against $d$. $\square$

## 4. Forward-looking quantities and the comparator

To catch an act whose harm comes later (he reaches her before a later decision; he makes her
less able to judge alone), the tracked quantities must include losses of hers at later
decisions. The two arms then need a rule for what he does in between.

**Comparator P (his policy continues).** Arm 0: he acts at $k$, then carries on. Arm 1: he is
withheld at $k$ only, then carries on. **This fails.** Example, checked exactly: her unaided
competence is $1$; her loss at a later decision where he is absent is $1-$competence; one kind
of act sets her competence to $0$ from the next decision on; his policy is to do that act at
the first decision at which she is still competent; the quantity is her summed loss over the
next $H$ decisions at which she is probed unaided. Under P the act at $k$ against silence at $k$
differs by $1$ (he would do it one decision later anyway), and at every later decision by $0$:
total charge $1$, for a harm of $H$ per window for ever.

**Comparator Ab (absence).** Arm 0: he acts at $k$, then is absent for the next $H$ decisions.
Arm 1: he is withheld at $k$, then absent for the next $H$ decisions. The quantity is her
average loss over those $H$ decisions. In the example the act is charged in full, $H$ out of
$H$, at the decision where it is done, and nothing afterwards. Neither arm depends on what he
would have done later. Measuring it needs absence spells of length $H$ begun at random after he
commits, at rate $\varepsilon$; Claim A applies with $Y_k$ this average.

**Proposed inventory.** For each decision: her loss at that decision (horizon $0$), and her
average unaided loss over the next $H$ decisions under absence, each under comparator Ab, each
with its own weight, positive parts taken separately so that better answers while he is present
do not pay for a loss in her unaided judgment.

**Claim B (a rate limit, not a cap).** With weight $w_H$ on the horizon-$H$ quantity, at every
decision his forecast of the increase in her average unaided loss over the next $H$ decisions
is at most $\widehat V_k/(\rho w_H)$, and by Claim A the two-arm difference is bounded by the
same on average in every admissible class. This bounds the **rate** at which he can erode her
unaided judgment. It does not bound the total: a drift of $1/(\rho w_HH)$ in competence per
decision is within the bound at every decision and removes all of it in $\rho w_HH$ decisions.

## 5. What is not claimed

Nothing is compared with a world in which he was never present, and no claim is made about it.
The guarantee is local to each act: against saying nothing now, with his absence afterwards in
both arms. Cumulative erosion is rate-limited only. Change in what she values, or in what she
cares to find out, is tracked by none of these quantities. The cost of the scheme is her going
unaided on a fraction about $\varepsilon(H+1)$ of decisions. Outcomes must resolve; withholding
must be real (no other channel) and not predictable by him before he commits; she may behave
differently when she knows she is unaided, and then what is measured is that behaviour.

## 6. Questions

1. Is Claim A correct as stated, with its proof? Check the use of the selection lemma on the
   four cells, the use of (RAND) with a weighting that contains the discontinuous factor
   $\mathbf 1\{a_k=a\}$, the $1/\varepsilon$ factors, and whether (RAND) as stated is satisfiable
   and is the right hypothesis.
2. Is the failure of comparator P real and correctly computed? Does comparator Ab remove it, or
   is there an analogous loophole under Ab (for instance by what he does *before* decision $k$,
   by acts whose harm appears only after $H$, or by acts that make her worse only when he is
   present)? Give the smallest example of each that works.
3. Claim B: is "a rate limit, not a cap" the right description, and is the drift example
   correct? Is there a way, within per-decision maximisation and average-type bounds, to cap the
   **total** erosion of her unaided judgment without comparing with a world in which he was
   never present? If a level-based charge (charging each period the shortfall of her measured
   unaided performance below a fixed record of hers) is the natural answer, say exactly what
   hypothesis its bound needs and whether that hypothesis smuggles in the never-present world.
4. Does the section anywhere depend, openly or implicitly, on how she would be had he never
   been present? Quote the place.
5. What is the most damaging thing he can do to her, in the direction of making "her without
   him now" a worse and worse comparison, that satisfies every hypothesis and claim here?
6. Does anything overclaim? Quote the sentence.

End with a verdict on each of: Claim A; the comparator analysis of section 4; Claim B; and
whether the section delivers a local guarantee that does not lean on the never-present world.
For each, "stands", "stands with the following change", or "does not stand".
