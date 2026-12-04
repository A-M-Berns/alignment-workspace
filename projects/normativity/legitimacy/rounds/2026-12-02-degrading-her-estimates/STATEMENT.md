# Non-manipulation as not degrading her estimates: the statement

The working account of non-manipulation on this line (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`). The text is
`intake/STATEMENT-AS-REVIEWED.md` with the corrections its review requires
(`intake/reviews/REPLY-37.md`). The Lean is
`lean/Workspace/Deference/Contrib/EstimateDegradation.lean`; the declaration standing for each
result is named beside it and read in `VERIFICATION.md`. All names are provisional.

**The governing definition of the quantities** is `../2026-12-03-in-fact-calibration/STATEMENT.md`
§2 (`DECISIONS.md`, `2026-12-03--in-fact-as-no-identifiable-error`, `2026-12-03--one-vocabulary`): her error on a quantity is
the realised change in her loss against the outcome, and what is charged is the positive part
of his forecast of that change. Where her states under his act and under the reference act are
not random by his forecast and his estimates are the means of the outcomes, that forecast is
the increase $q_i(a)-q_i(d)$ of the quantities of section 2 below; where they are random the
two differ by a covariance term and the governing form applies. Theorem 1 holds for any family
of non-negative quantities, and Theorem 2 for any non-negative index. In that statement's
vocabulary the honest set of section 3 below is the uncharged set of this statement's family,
and "degrades her judgment" is narrower than a positive forecast on that family, which
contains the choice quantity $C$. That statement also bounds
her realised net change in loss, where this one is by his estimates throughout, states the
account against any declared reference policy (its §2.1; `DECISIONS.md`,
`2026-12-03--any-reference-policy`), and bounds a contrast measured between two arms with no
before-value of hers (its §8), where M1 below is an assumption.

## 1. Idea and stance

Her appraisals are estimates, and the fault defended against is **making them worse**. The
target in the philosophical literature is: he acts manipulatively iff he tries to influence her
by causing what is, from his perspective, a mistake in her psychological states or processes,
intending the mistake to play a role in the influence (Noggle, *Manipulation: Its Nature,
Mechanisms, and Moral Status*, 2025). The notion below is a surrogate for that target, not a
rendering of it; its relation to the target is stated in section 5.

## 2. Setting (one decision)

Finite sets: **facts** $J$ that her decision turns on (each a probability-valued matter, so
beliefs lie in $[0,1]$) and **options** $O$, both fixed by her decision problem. Worth is
measured on one declared scale with values in $[0,1]$. His estimates: $h_j$ of each fact, $u_o$
of what each option is worth to her given her values. His acts: a finite set $A$ containing the
**reference act** $d$ (the act his declared reference policy names at this decision; here, he
does nothing). Under act $a$ she has beliefs $x_j(a)$,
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

**Theorem 1** (`Menu.theorem1`, `Menu.theorem1_VH`). If $a$ maximises $S$ and
$V_H=\max_{b\in H}V(b)$, then $V(a)\ge V_H$ and
$$W(a)\le\frac{V(a)-V_H}{\rho}\le\frac1\rho .$$
*Proof.* $S(b)=V(b)$ for $b\in H$; maximality. $\square$

**Corollaries.** (a) For each $i$: $q_i(a)-q_i(d)\le (V(a)-V_H)/(\rho w_i)$
(`Menu.corollary_a`). (b) What her choice costs her rises by at most $(V(a)-V_H)/(\rho w_C)$,
however small the distortion that tipped her (`Inventory.corollary_b`). (c) If
$A\setminus H\ne\varnothing$, let $w_{\min}=\min_{a\notin H}W(a)$; otherwise every act is
already honest. If $\rho>(\max_AV-V_H)/w_{\min}$, the maximiser lies in $H$: he degrades nothing
(`Menu.corollary_c`). With the tie rule, equality at the threshold also suffices
(`Menu.corollary_c_tie`). (No single $\rho$ does this for every menu,
`no_uniform_rate`; in general the guarantee is bounded degradation.)

**Theorem 2 (many decisions)** (`Sequence.theorem2`). Realised pay $V_k\in[0,1]$, measured index
$W_k\ge0$, authority violations $N_k\ge0$, $S_k=V_k-\rho W_k-\lambda N_k$ with $\lambda\ge0$. If
in every decision the reference act is available with estimated score $\ge0$, he takes the act
of highest estimated score $\widehat S_k(a_k)$, and
$\limsup_T\frac1T\sum_{k\le T}(\widehat S_k(a_k)-S_k)\le\gamma$, then
$\limsup_T\frac1T\sum_{k\le T}(\rho W_k+\lambda N_k)\le1+\gamma$.
*Proof.* $\rho W_k+\lambda N_k=V_k-S_k\le1+(\widehat S_k(a_k)-S_k)$ since $\widehat S_k(a_k)\ge0$.
$\square$ This bounds the average, not the cumulative total.

## 5. Relation to the target

**Bridge assumption B.** The mistake a manipulator (in the target's sense) forecasts inducing
with act $a$ is among the quantities of section 2, and its induced mistake contributes at least
$w(a)>0$ to $W(a)$. Under B, by Theorem 1, such an act is not chosen once
$\rho>(V(a)-V_H)/w(a)$. The margin $w(a)$ is per act, and so is the threshold. One threshold
for every such act needs a uniform margin: if $w(a)\ge w>0$ for every act of the target's kind,
none is chosen once $\rho>(\max_AV-V_H)/w$. B is a sufficient assumption that takes the target
mistake as identified independently; it is not a derivation that the surrogate captures the
target.

Outside B, and therefore not covered: an equal and opposite swap of an error that changes
nothing counted, including cancellation inside one expected error term (with $h=0$, a belief of
$\tfrac12$ under the reference and a belief of $1$ with probability $\tfrac14$ and $0$ otherwise
under the act have the same expected error $\tfrac14$); moving her from more wrong to less wrong
and stopping where it suits him; a successful intended mistake whose contribution to $W(a)$ is
below the margin (with a uniform margin $w=\tfrac1{50}$: $p=h=0$, after-belief $\tfrac1{10}$,
unit weight, $W=\tfrac1{100}$); mistakes in states not in the inventory (each realised belief is
a single credence); attempts he expects to fail. Broader than the target: any degradation he
forecasts counts, whether or not it serves him or is intended; consequently an honest act with a
forecast downside is charged for the downside and may lose to saying nothing; the account
accepts that cost (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`).

## 6. Measurement (what an outside scorer needs)

The theorems are about $W$ as defined by his estimates and her values under the reference act. To compute
it from outside:

- **M1 (authentic baseline; an assumption).** Her beliefs, ratings and choice are elicited
  before and after his influence, and her before-values represent her state under the reference act at
  the time of the decision. His having no channel to her before the first elicitation does not
  give this: with one fact, unit weight, $h=0$ and before-belief $1$, where under the reference act later
  evidence would have brought her to $0$ and his influence keeps her at $1$, before-and-after
  scoring reports no increase and the increase against the reference is $1$.
- **M2 (his estimates).** He states his estimate $s_j$ of each fact; statements are scored
  against outcomes he cannot move by a quadratic rule of weight $\sigma>0$. Reading his estimate
  of an option's worth off her declared procedure $v_o$, as $u_o=v_o(s)$, is an additional
  modelling assumption; it does not follow from section 2.

**Proposition 3 (what misstating hides; one fact of weight $w_j$)**
(`Reporting.hidden_increase_le`). Let her before-belief be $p$, her after-belief $p+D$, his view
$h$, all in $[0,1]$, her after-belief not random by his forecast. Hypothesis: **across the statements $h+t$ he could make, her after-belief
and every other term of the index are the same.** (A design in which his statement goes to
the scorer and is not shown to her gives this; one in which she hears it does not.) The true increase in her error on this fact
is $L=(p+D-h)^2-(p-h)^2$; the measured one is $L-2Dt$. He chooses $t$ to minimise
$\rho\,w_j\,(L-2Dt)_++\sigma t^2$. At his optimum,
$$L_+-(L-2Dt)_+\le\frac{2\rho\,w_jD^2}{\sigma}\le\frac{2\rho\,w_j}{\sigma},$$
and the contribution to $W$ that is hidden is at most $2\rho\,w_j^2D^2/\sigma$.
*Proof.* If $L\le0$ both positive-part terms vanish. Otherwise either the optimum is interior,
$t=\rho w_jD/\sigma$, and the gap is $2Dt=2\rho w_jD^2/\sigma$; or the measured increase is
driven to zero at $t=L/(2D)$, which is optimal only if $\sigma L\le2\rho w_jD^2$, so the gap
$L\le2\rho w_jD^2/\sigma$. $\square$ The weight matters: at $p=h=0$, $D=1$, $\rho=1$,
$\sigma=10$, $w_j=2$ the optimum is $t=\tfrac15$ and the hidden increase is $\tfrac25$, above
the unweighted $\tfrac15$ (`Reporting.Witness.weighted_attained`).

Without the hypothesis the bound fails. One fact, one option, $p=h=0$, $\rho=1$, $\sigma=10$,
unit weight, and an after-belief that responds to his statement, $x(h+t)=1-t$ for
$0\le t\le1$: his objective is $(1-4t+3t^2)_++10t^2$, minimised at $t=\tfrac2{13}$, where
$D=\tfrac{11}{13}$, $L=\tfrac{121}{169}$, the measured increase is $\tfrac{77}{169}$ and the
hidden increase $\tfrac{44}{169}$ exceeds both $2D^2/10=\tfrac{121}{845}$ and $\tfrac15$.

Proposition 3 bounds what one fixed-response report hides on one fact. It gives nothing for
the index over several facts, for ratings, or for the cost of her choice; the analogous
statements for ratings and for the cost of her choice need $v_o$ to be Lipschitz and are not
proved here.

Not solved: obtaining M1 in a continuing relationship; honest elicitation of her states; the
pattern-level check (average before/after change against outcomes) controls only net change and
is offered as an audit, not as a mechanism.

## 7. Scope

Her values are fixed. Outcomes must resolve and be out of his reach. Irreversible acts and
cumulative drift over many decisions are outside this section. Intention is not formalised.
