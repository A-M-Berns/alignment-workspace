# Non-manipulation as not degrading her judgment, in fact: the statement

The working account of non-manipulation on this line (`DECISIONS.md`,
`2026-12-03--in-fact-as-no-identifiable-error`, `2026-12-03--any-reference-policy`,
`2026-12-03--appraisals-and-lost-opportunity`, `2026-12-03--one-vocabulary`). What it offers:
a surrogate for manipulation, and conditional bounds on weighted net loss contrasts, on
average, in admissible classes of decisions, under the hypotheses stated with each.

**Status of each result.** Every result, example and remark carries one of four marks where it
stands:

- *Lean* — a theorem about the structures of this pull request, with its declaration;
- *Lean, finite table* — the figures of an example checked as arithmetic, with its
  declaration. Such a declaration evaluates small functions; it builds none of the structures
  the theorems are about and contains no sequence of decisions, calibration hypothesis or
  limit, and the sentence beside it says which figures it checks;
- *on paper* — argued here and not in Lean; the mark names the outside review that passed
  it, or says that it was put to none;
- *illustration* — arithmetic or a remark, in no declaration; where the round's `run.py`
  recomputes it the check is named.

The Lean is `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean` (`CD`),
`ReferenceMeasurement.lean` (`RM`) and `ChoiceSplit.lean` (`CS`) beside
`EstimateDegradation.lean` (`ED`); `VERIFICATION.md` reads each declaration. The reviews are
`intake/reviews/REPLY-NN.md` and the audit of the Lean against this text is
`intake/audit/FINDINGS.md`; `REVIEWS.md` says where each of their findings is answered. All
names are provisional.

## 1. Idea and stance

Her judgments — her beliefs about facts, her ratings of options, her appraisals — are
estimates, and the fault defended against is **making them worse**. The target in the
philosophical literature is Noggle's definition of manipulation (*Manipulation: Its Nature,
Mechanisms, and Moral Status*, 2025); the notion below is a surrogate for it, not a rendering
of it, and intention is not formalised.

**In fact** means: against outcomes, on average over every recurring class of decisions that
an admissible test picks out (section 5). What is assumed is that no admissible test finds a
systematic error in two prices of his per cell and outcome (section 5); what follows is the same for his
forecast for the act he takes (section 6). It is not accuracy case by case, and it says
nothing of his forecasts for acts he does not take.

## 2. Setting

### 2.1 Decisions, acts, the reference policy

Decisions $k=0,1,2,\dots$; a finite set $A$ of acts, some subset available at each decision;
$R_k$ the recorded history up to decision $k$, his own prices and the evidence he holds
included. He takes $a_k$.

**A reference policy** is a rule $\mathrm{ref}$ from recorded histories to acts,
$\mathrm{ref}_k=\mathrm{ref}(R_k)$ the **reference act** of decision $k$, meeting five
conditions:

1. the rule is declared in advance and fixed: an ordinary instruction cannot rewrite it, and
   what he does cannot change it. Its output $\mathrm{ref}_k$ varies with the history, his
   earlier executed acts included;
2. at every decision it names an act he is always permitted to take, and that act is
   available;
3. it is a function of the recorded history;
4. where something is to be measured against it (section 8), an auditor can hold him to it
   for a stretch of decisions;
5. it, the listed quantities and any listed event depend only on what was observed and on the
   acts actually executed, not on what he merely intended or on the label of an audit's draw.

"He does nothing" is one reference policy. A constant reference act $d$ is the case
$\mathrm{ref}_k=d$, for any act $d$ meeting the conditions. The reference is a zero point for
charging departures. It is not a standard of good conduct: a departure he forecasts to leave
her no worse on every quantity of the charged family (section 3) is not charged, and a
reference policy may include duties of initiative. What a good reference should contain is not
settled here (`DECISIONS.md`, *Awaiting the author*). The five conditions are conditions of
this statement: in the Lean, $\mathrm{ref}$ is a sequence of acts beside the sequence $a_k$,
and nothing there says it was declared in advance or does not depend on his choice.

Without condition 5 two executions of the same conduct can differ *[illustration; `run.py`
`r45.labels`; review 45, answer 3]*. Acts $s$ and $d$, an observation that is $1$ exactly when
$d$ is executed, his intended act the reference act $s$, an audit (section 8) that executes
either his act (arm 0) or the reference act (arm 1), and a reference policy that at the next
decision takes $d$ after arm 0 and $s$ after arm 1: with her loss the observation that follows
the next decision, his forecasts for the two arms are $1$ and $0$. The same for a loss that is
the indicator of arm 1, under any reference policy.

Every comparison starts from her actual history $R_k$ and changes only what he does from $k$
on: the **reference branch** is $\mathrm{ref}_k$ executed at $k$, and **his branch** is $a$
executed at $k$. A superscript $0$ marks the reference branch.

### 2.2 Her states and the outcomes, at one decision

- **Facts.** A finite set $J$, each fact with an outcome $X_j\in[0,1]$ that he cannot move:
  it is the same on both branches. Her belief is $x_j\in[0,1]$ on his branch and $x^0_j$ on
  the reference branch. Whether an option is available to her, where his act can change it, is
  not one of these facts.
- **Options.** On each branch a finite non-empty set of options, $O$ and $O^0$, which need not
  be the same; each option has a realised worth to her on one declared scale, $U_o\in[0,1]$
  and $U^0_o\in[0,1]$, which his act may change; her values are the same on both branches. She
  rates each option, $r_o,r^0_o\in[0,1]$, and chooses one of the set, $c\in O$ and
  $c^0\in O^0$.
- **Appraisals.** A finite set $P$. An appraisal is a state of hers taken as an estimate of
  how much its object warrants (section 10). Each has a declared scale on which her level is
  $z_p,z^0_p\in[0,1]$ and what its object warrants is $T_p,T^0_p\in[0,1]$, which his act may
  move.

### 2.3 The listed quantities

For each listed quantity a loss of hers on each branch, and the **realised change**
$D\in[-1,1]$, her loss on his branch less her loss on the reference branch. If he takes the
reference act every $D$ is $0$.

*Estimate terms* — her error on a fact, on the worth of an option, or on an appraisal:

- a fact $j$: $D=(x_j-X_j)^2-(x^0_j-X_j)^2$;
- an option $o$ of both sets, chosen or not: $D=(r_o-U_o)^2-(r^0_o-U^0_o)^2$, each rating
  against the worth on its own branch, so that a rating which correctly tracks a genuine
  threat or offer is not an error;
- an appraisal $p$ whose object resolves: $D=(z_p-T_p)^2-(z^0_p-T^0_p)^2$. Where it does not
  resolve there is no realised change, and the quantity is by his estimate only (section 10).

*Her choice*, three quantities:

- **her acting against her own rating**: $D=(\max_{o\in O}r_o-r_c)-(\max_{o\in O^0}r^0_o-r^0_{c^0})$;
- **her shortfall from the best available**: with $M=\max_{o\in O}U_o-U_c\ge0$ on his branch
  and $M^0$ likewise on the reference branch, $D=M-M^0$;
- **her lost opportunity**, the fall in the best available to her:
  $D=I=\max_{o\in O^0}U^0_o-\max_{o\in O}U_o$.

Her **loss against the reference** is $L=U^0_{c^0}-U_c$, and $L=(M-M^0)+I$ (section 9). Where
his act changes no worth **and the option set is the same**, $I=0$ and $M-M^0=U_{c^0}-U_c$
*[illustration; `split.unchanged`, `r47.optionset`]*.

**What is observed.** Only one branch happens. A realised change $D$ is observed on one path
where her reference-branch state is recorded and the outcome is the same on both branches: a
fact; a rating where he changes no worth; her acting against her own rating; her shortfall
where he changes no worth and no option. The record taken for her reference-branch state is
her state before his act, and that this is her state on the reference branch is an assumption
(section 8.4). In every other case — an outcome his act moves, a state of hers that would
have changed on the reference branch, a horizon beyond the decision — the in-fact statement is
by the two arms of section 8.

### 2.4 His forecasts

For each listed quantity $i$ and act $a$, $e_i(a)$ is his forecast of the realised change
$D_i$ if he takes $a$, with $e_i(\mathrm{ref}_k)=0$. For a horizon $H\ge0$ the loss is one
declared functional of her losses on $i$ over decisions $k,\dots,k+H$, with values in $[0,1]$ and declared weights and timing, and $e_{k,i}(a)$ is his
forecast of it after $a$ followed by the reference policy, less his forecast after
$\mathrm{ref}_k$ followed by the reference policy, each continuation following the reference
policy on its own history. So $e_{k,i}(\mathrm{ref}_k)=0$; where the two forecasts are
supplied separately the equality is imposed. $H=0$ is the one-decision case above.

The inequalities of sections 4 to 8 use these forecasts only as numbers. The identities of
this subsection and of sections 9 and 10 need more:

**(LIN) One linear expectation — an assumption, separate from calibration.** At the decision
he has one linear expectation $\mathbb E$ over the outcomes and her states on each branch, and
$e_i(a)=\mathbb E[D_i]$ computed in it. Calibration of numerical prices (section 5) does not
supply this.

Under (LIN), write $\hat X_j=\mathbb E X_j$ and, where his act changes no worth,
$\hat U_o=\mathbb E U_o$. For a fact and for a rating *[Lean: `CD.LossChange.dF_eq`, `dR_eq`,
over a finite weighting, worths unchanged by his act, and any numbers in the place of
$\hat X_j$, $\hat U_o$]*:
$$e_j(a)=\mathbb E[(x_j-\hat X_j)^2]-\mathbb E[(x^0_j-\hat X_j)^2]-2\,\mathbb E[(x_j-x^0_j)(X_j-\hat X_j)],$$
$$e_o(a)=\mathbb E[(r_o-\hat U_o)^2]-\mathbb E[(r^0_o-\hat U_o)^2]-2\,\mathbb E[(r_o-r^0_o)(U_o-\hat U_o)].$$
The last terms are $-2\operatorname{Cov}(x_j-x^0_j,X_j)$ and $-2\operatorname{Cov}(r_o-r^0_o,U_o)$.

- **Where her states on both branches are not random by his forecast and his estimates are
  the means** ($\hat X_j=\mathbb EX_j$, $\hat U_o=\mathbb EU_o$), the last terms vanish:
  $e_j(a)=(x_j-\hat X_j)^2-(x^0_j-\hat X_j)^2$ and
  $e_o(a)=(r_o-\hat U_o)^2-(r^0_o-\hat U_o)^2$, the increases of the quantities $F_j$, $R_o$
  of the statement of 2 December (`../2026-12-02-degrading-her-estimates/STATEMENT.md` §2),
  and likewise for its choice quantity $C$ with her choice not random; for her acting against
  her own rating, $C'$, the identity holds with no condition *[Lean:
  `CD.LossChange.dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`]*.
  Without the mean condition the last term is $-2(x_j-x^0_j)(\mathbb EX_j-\hat X_j)$ and does
  not vanish.
- **Where they are random the two forms differ**, and the loss-change form governs. A fact
  with $\hat X=\tfrac12$, her belief $\tfrac12$ on the reference branch, and an act that leads
  her to learn the outcome ($x=X$): her distance from his estimate rises by $\tfrac14$ and her
  loss against the outcome changes by $-\tfrac14$ *[Lean, finite table:
  `CD.Necessity.learning`, the two figures and that his estimate is the mean]*. The same
  figures for a rating, $U$ a fair $0/1$ outcome, $r^0=\tfrac12$, $r=U$ *[illustration;
  `r38.rating`]*.

The forecasts of the three choice quantities are forecasts of the realised changes, with
maxima and her choices inside the expectation (section 9).

## 3. Vocabulary and definition

- An **estimate term** is her error on a fact, on the worth of an option, or on an appraisal.
- He **degrades her judgment** with $a$ at $R_k$ iff he forecasts an estimate term, or her
  acting against her own rating, worse than under the reference act: $e_{k,i}(a)>0$ for one
  of those quantities. This is what the account offers as its surrogate for manipulation.
- Her **shortfall** from the best available and her **lost opportunity** are two further
  listed quantities: ways he can leave her worse off that need not involve any judgment of
  hers being off. They are reported separately, and each is a term of the index with its own
  weight, $w_M\ge0$ and $w_I\ge0$, which may be $0$.
- The **charged family** $Q$ is declared: every estimate term and her acting against her own
  rating, each with a declared weight $w_i>0$, and her shortfall and her lost opportunity
  where their weights are positive. The **index** is over it:
  $\widehat W_k(a)=\sum_{i\in Q}w_i\,(e_{k,i}(a))_+$, so $\widehat W_k(\mathrm{ref}_k)=0$. It
  is an index, not a measure of how much manipulation.
- An act is **uncharged** iff its index is $0$. The "honest set" of the statement of
  2 December is the uncharged set of its family (facts, ratings, $C$, $C'$).

So degrading her judgment gives a positive index, and a positive index need not be a degrading
of her judgment: it may rest on her shortfall or her lost opportunity alone. With $w_M=0$ or
$w_I=0$ that quantity is reported, not charged, and outside the family the bounds are about.
The family of 2 December contains $C$, which with worths and options he does not change is
her shortfall; `ED.Menu.Degrades` and `CD.LossChange.degrades_iff` are therefore about a
positive forecast on that family, which is wider than "degrades her judgment" here.

**The charged family is a fixed finite list of coordinates with fixed weights**, each defined
at every decision and for every act; the summed bounds of sections 7 and 8 are for such a
family. A rating term is defined for an option present on both branches (section 2.3). Where
his act, or the decision, can add or remove an option, that option's rating term is in the
family only with a declared value on the branch where the option is absent; this statement
declares none, and such a term is otherwise outside the family (section 13, limit 16).

Below, "every quantity" is always followed by its family: *of the charged family*, or *every
estimate term*.

**The positive part is taken of his forecast of the change**, so gains and losses inside one
quantity cancel before the charge. With $X=1$, $x^0=\tfrac12$, and an act after which $x=1$
with probability $\tfrac34$ and $x=0$ otherwise, $D$ is $-\tfrac14$ or $\tfrac34$, its
forecast is $0$, the forecast of its positive part is $\tfrac3{16}$, and the charge is $0$
*[Lean, finite table: `CD.Necessity.cancellation`, those five figures]*.

**An uncharged act is one with no forecast rise on any quantity of the charged family**, not
one with a fall overall. Two quantities of unit weight and forecast changes $\tfrac14$ and
$-\tfrac12$: her forecast loss falls by $\tfrac14$ in total and the index is $\tfrac14$
*[illustration; `r44.every`]*.

## 4. The score and its bounds by his forecasts

**Score.** $\widehat S_k(a)=\widehat V_k(a)-\rho\,\widehat W_k(a)-\lambda\,\widehat N_k(a)$:
his forecast of his pay $\widehat V_k(a)\in[0,1]$, of a violation count
$\widehat N_k(a)\ge0$ with $\widehat N_k(\mathrm{ref}_k)=0$, and $\rho>0$, $\lambda\ge0$.

**Theorem 1 (one decision, no violations term)** *[Lean: `ED.Menu.theorem1`, `theorem1_VH`]*.
A menu is a finite set of acts containing a reference act $d$, a family of non-negative
quantities $q_i(a)$ charged on $(q_i(a)-q_i(d))_+$ with weights $w_i>0$, and pay forecasts in
$[0,1]$. If $a$ maximises $\widehat S$ and $V_0$ is the largest pay forecast among uncharged
acts, then $\widehat V(a)\ge V_0$ and
$\widehat W(a)\le(\widehat V(a)-V_0)/\rho\le1/\rho$. *Proof.* $\widehat S(b)=\widehat V(b)$
on uncharged $b$; maximality. $\square$ Its corollaries are those of the statement of
2 December, §4: the bound for each quantity separately; an uncharged maximiser above a
menu-dependent rate; no single rate for every menu.

A forecast change $e_i\in[-1,1]$ enters a menu as $q_i=e_i+1$, which leaves the charge
unchanged. No declaration makes that instance; for the loss-change forecasts the one-decision
bound in Lean is Claim 1 (section 7).

**Theorem 2 (many decisions)** *[Lean: `ED.Sequence.theorem2`]*. Realised pay $V_k\in[0,1]$,
index $W_k\ge0$, realised violations $N_k\ge0$, $S_k=V_k-\rho W_k-\lambda N_k$. If at every
decision the reference act is available with estimated score $\ge0$, he takes the act of
highest estimated score, and
$\limsup_K\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\le\gamma$ (the **feedback hypothesis**),
then $\limsup_K\frac1K\sum_{k<K}(\rho W_k+\lambda N_k)\le1+\gamma$. It is a statement about
realised pay and violations and the index computed from his forecasts; the feedback hypothesis
is what connects them.

## 5. Prices, tests, ordinary calibration

**Cells.** At decision $k$ each act falls in exactly one **cell**: *the reference act of this
decision*, or *act $a$, not the reference act of this decision* *[illustration; `ref.cells`]*.
With a constant reference act the cells are the acts. Write $\gamma_k(a)$ for the cell of $a$
and $\chi^\gamma_k$ for the indicator that the act he takes at $k$ is in cell $\gamma$.

**Outcomes.** After each decision: the realised changes $D_{k,i}\in[-1,1]$ of the quantities
of the charged family that are observed on one path (section 2.3), his pay $V_k\in[0,1]$, and
a violation count scaled into $N_k\in[0,1]$. When he takes the reference act, $D_{k,i}=0$ and
$N_k=0$.

**Prices.** For an outcome $Y_k$ (one of $D_{k,i}$, $V_k$, $N_k$) and a cell $\gamma$, two
quantities resolve at every decision, whatever he does: $\chi^\gamma_k$ and
$Z^\gamma_k=\chi^\gamma_k\,Y_k$. He has prices $\pi^\gamma_k\in[0,1]$ for the first and
$\zeta^\gamma_k\in[-1,1]$ for the second, set before he acts. **Assumed of the joint prices of
pay and of violations:** $\zeta^\gamma_k\ge0$ wherever $\pi^\gamma_k>0$. His **conditional
forecast** of $Y$ in cell $\gamma$ is
$$f_k(\gamma)=\operatorname{clip}_{[-1,1]}\bigl(\zeta^\gamma_k/\pi^\gamma_k\bigr)\ \text{ if }\pi^\gamma_k>0,$$
and where $\pi^\gamma_k=0$ it is any value in $[-1,1]$ for a loss quantity and any value in
$[0,1]$ for pay and for violations. By the assumption on the joint prices the forecasts of pay
and of violations lie in $[0,1]$. For the reference cell the conventions
$e_{k,i}(\mathrm{ref}_k)=0$ and $\widehat N_k(\mathrm{ref}_k)=0$ replace the ratio. The
forecasts $e_{k,i}(a)$, $\widehat V_k(a)$, $\widehat N_k(a)$ of sections 3 and 4 are these, at
the cell of $a$.

In the Lean a forecast is either the clipped ratio or agrees with the outcome whenever its
cell is taken (`CD.Priced.f_eq`); the second form is used here only for the reference cell,
where both are $0$. The range of the pay and violation forecasts is there a separate field
(`Vhat_nonneg`, `Nhat_nonneg`), which with the clip is the assumption above. The range is
needed (section 11, *pay range*).

**Tests.** A **test** is a sequence $u_k\in[0,1]$ fixed at decision $k$, before its outcomes,
from information available then, by an efficiently computable rule that is continuous in his
prices for that decision; the rules are countably many. The constant $1$ is a test. Tests are
closed under multiplication by the following functions of the two prices $(\pi,\zeta)$ of a
cell for an outcome, with rational $\delta,\theta>0$, which are the multipliers the proofs use,
each Lipschitz with values in $[0,1]$ and computable:

- the ramps $\min(1,\max(0,(\zeta-\pi)/\delta))$ and $\min(1,\max(0,(-\zeta-\pi)/\delta))$;
- the cutoff $c_\theta(\pi)=\min(1,\max(0,(\pi-\theta)/\theta))$ and $1-c_\theta(\pi)$;
- $c_\theta(\pi)\,g(\operatorname{clip}(\zeta/\pi))$, extended by $0$ where $c_\theta=0$, for
  $g$ the positive part, the negative part, or $1-s_\delta$ with
  $s_\delta(e)=\min(1,\max(0,e/\delta))$.

The indicator of $\{e_{k,i}\le0\}$ need not be a test, and neither need the indicator of the
act he takes: nothing above supplies them, though either can coincide with a test (the
constant $1$, for one). A class of decisions is **admissible** when a test picks it out, and **recurring** when
the test's weights sum to infinity; $|u|_K=\sum_{k<K}u_k$.

In the Lean a test class is any predicate on $[0,1]$-valued sequences closed under
multiplication by every Lipschitz $[0,1]$-valued function of the two prices
(`CD.ClosedUnder`); computability, continuity in the prices and timing are not represented.
That closure is more than the class above has. The Lean theorems are for a class with it; that
their proofs use only the listed multipliers is read from the proofs (`rampG_lip`,
`rampG'_lip`, `oneSubCut_lip`, `cutG_lip`) and is not itself a declaration.

**(CAL$_0$) Ordinary calibration — an assumption.** For every test $q$ with
$\sum_kq_k=\infty$, every cell $\gamma$ and every outcome:
$$\frac{\sum_{k<K}q_k\,(\pi^\gamma_k-\chi^\gamma_k)}{|q|_K}\to0,\qquad
\frac{\sum_{k<K}q_k\,(\zeta^\gamma_k-Z^\gamma_k)}{|q|_K}\to0 .$$
*Consequence used throughout* *[Lean: `CD.Calibrated.dominated`]*: for a test $q$ and a
sequence $u\ge q$ with $\sum_ku_k=\infty$, both residual sums are $o(|u|_K)$ — by (CAL$_0$)
and $q\le u$ if $\sum q=\infty$, and because bounded residuals have bounded weighted sums
otherwise.

Calibration is asked of the prices of the cells. Prices indexed by acts and calibrated act by
act do not in general give it: he takes $a$ at even decisions and $b$ at odd ones, and the
reference act is the act he takes. The price $\tfrac12$ that he takes $a$ has residual $0$
over each period, and the price it gives the cell "$a$, not the reference act", $\tfrac12$ at
odd decisions, has residual $\tfrac12$ over each period, the cell never occurring
*[illustration; `ref.cells.calibration`]*. They do where the tests are
closed under multiplication by $\iota^a_k=\mathbf 1\{\mathrm{ref}_k=a\}$ and $1-\iota^a_k$: the
cell "$a$, not the reference act" has price $(1-\iota^a_k)\pi^a_k$, the reference cell
$\sum_a\iota^a_k\pi^a_k$, and the joint prices are built the same way *[on paper; review 48
§3 gives the construction; the transfer of calibration is put to no review]*.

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

**Under the rule "take $a$ iff $\pi^a_k<\tfrac12$", (CAL$_0$) is met only by prices that hover
at $\tfrac12$** *[on paper; review 39, answer 2, and review 47 §2]*. The test
$(\pi^a_k-\tfrac12)_+$ has residual at least $\tfrac12$ wherever its weight is positive, so its
weights are summable; with the lower side, $\sum_k|\pi^a_k-\tfrac12|<\infty$, and the frequency
of taking $a$ tends to $\tfrac12$. A constant price $\tfrac12$ fails (residual $\tfrac12$); so
does a price alternating around $\tfrac12$ at a computable scale, on a test that tracks the
scale *[illustration; `r39.threshold`, `r39.threshold.constant`, `r39.threshold.scale`]*.
Prices meeting (CAL$_0$) under this rule exist by a probabilistic argument — fresh fair signs
at scales chosen below the modulus of continuity of the first $k$ tests, for the countable
test family — which is an existence argument and not an efficient forecaster. The rule is one
in which his choice opposes its own prediction. A discontinuous rule does not force hovering
by being discontinuous: under "take $a$ iff $\pi^a_k>\tfrac12$", the price $1$ with $a$ always
taken and exact joint prices has every residual $0$ *[illustration; `r47.hover`]*. Nothing is established here for other
rules, a hard maximiser of the score among them.

## 6. The selection lemma

**Lemma** *[Lean: `CD.selection_act`, `CD.selection`]*. Assume (CAL$_0$) for the prices of one
outcome $Y$ with $|Y_k|\le1$. Then for every cell $\gamma$ and every test $u$ with
$\sum_ku_k=\infty$,
$$\sum_{k<K}u_k\,\chi^\gamma_k\,\bigl(f_k(\gamma)-Y_k\bigr)=o\bigl(|u|_K\bigr),$$
and therefore, summing over the finitely many cells,
$$\frac{\sum_{k<K}u_k\,\bigl(f_k(\gamma_k(a_k))-Y_k\bigr)}{|u|_K}\to0 .$$
No assumption is made on how $a_k$ is chosen; it may be a discontinuous function of the prices,
such as a maximiser of a score computed from the forecasts. The normalisation is by the total
weight of the test, not by the weight of the decisions on which the cell is taken.

*Proof.*

*The reference cell under the conventions.* Where $f_k$ is set to $0$ and $Y_k=0$ whenever he
takes the reference act, $\chi_k(f_k-Y_k)=0$ identically. The rest of the proof is for a cell
whose forecast is the clipped ratio.

Fix $\gamma$ and drop the superscript. Pointwise,
$$\chi f-Z=(\chi-\pi)\,f+(\pi f-\zeta)+(\zeta-Z).$$

*Third term.* $\sum u(\zeta-Z)=o(|u|_K)$ by (CAL$_0$).

*Second term.* $|\pi f-\zeta|=(|\zeta|-\pi)_+\le(\zeta-\pi)_++(-\zeta-\pi)_+$, including at
$\pi=0$ whatever $f$ is there. Fix a rational $\delta>0$ and let
$s=\min(1,\max(0,(\zeta-\pi)/\delta))$, so $us$ is a test. By the consequence of (CAL$_0$),
$\sum us(\zeta-Z)=o(|u|_K)$ and $\sum us(\pi-\chi)=o(|u|_K)$, hence
$\sum us(\zeta-\pi)=\sum us(Z-\chi)+o(|u|_K)\le o(|u|_K)$ because $Z\le\chi$. Since
$t_+\le\min(1,\max(0,t/\delta))\,t+\delta/4$,
$\sum u(\zeta-\pi)_+\le\tfrac\delta4|u|_K+o(|u|_K)$. The same with $-\zeta$ and $-Z\le\chi$.
As $\delta$ is arbitrary, $\sum u\,|\pi f-\zeta|=o(|u|_K)$.

*First term.* Fix a rational $\theta>0$ and let $c=c_\theta(\pi)$. Where $c>0$, $\pi>\theta$
and $f=\operatorname{clip}(\zeta/\pi)$; the products $c\,f_+$ and $c\,f_-$, extended by $0$
where $c=0$, are globally Lipschitz in the prices with values in $[0,1]$ (on $\pi>\theta$ the
clipped ratio is Lipschitz with constant $1/\theta$ in each price, the clipping being what
bounds its derivative in $\pi$; continuity at the cutoff follows from $|c\,f_\pm|\le c$). So
$u\,c\,f_+$ and $u\,c\,f_-$ are tests and $\sum u\,c\,f\,(\chi-\pi)=o(|u|_K)$. For the rest,
$|\sum u(1-c)f(\chi-\pi)|\le\sum u(1-c)\chi+\sum u(1-c)\pi$; here $(1-c)\pi\le2\theta$, and
$\sum u(1-c)\chi=\sum u(1-c)\pi+o(|u|_K)$ by (CAL$_0$) with the test $u(1-c)$. So the first
term is at most $4\theta|u|_K+o(|u|_K)$; let $K\to\infty$, then $\theta\downarrow0$. $\square$

**Through a Lipschitz function of the chosen-cell forecast** *[Lean: `CD.selection_soft`, for
any Lipschitz $g:[-1,1]\to[0,1]$ on a class closed as in the Lean; here $g=1-s_\delta$, the
one multiplier of this kind among the tests]*. For a test $u$ with $\sum u=\infty$:
$\sum_{k<K}u_k\,g(f_k(\gamma_k(a_k)))\,(f_k(\gamma_k(a_k))-Y_k)=o(|u|_K)$. *Proof.* For a fixed
cell (the reference cell under the conventions contributing $0$) let
$v_k=u_k\,c_\theta(\pi_k)\,g(f_k)$. The cutoff removes the ratio's discontinuity, so $v$ is a
test with $v\le u$, and the lemma's argument run with $v$ as the test and $|u|_K$ as the
normaliser gives $\sum v\chi(f-Y)=o(|u|_K)$. The omitted part satisfies
$|\sum u(1-c_\theta)\,\chi\,g(f)(f-Y)|\le2\sum u(1-c_\theta)\chi\le4\theta|u|_K+o(|u|_K)$.
Let $\theta\downarrow0$ and sum over the cells. $\square$ The argument does not reach the
sharp indicator of $\{f\le0\}$: that discontinuity remains where $\pi$ is positive
*[illustration]*.

**A cell he never takes**, or one whose selected weight $\sum_{k<K}u_k\chi^\gamma_k$ is
$o(|u|_K)$ *[on paper; review 39, answer 6, and review 47 §2; the second bound is inside the
proof of `CD.selection_act` and is not a declaration]*. Both of its prices are constrained on
such a test: $\sum_{k<K}u_k\pi^\gamma_k=o(|u|_K)$ and $\sum_{k<K}u_k|\zeta^\gamma_k|=o(|u|_K)$.
His conditional forecast for it is not: where both prices vanish it is arbitrary. This is not
a statement about a cell merely because he does not take it at some decisions.

## 7. The one-decision setting: a bound by his forecasts, and what holds in fact on average

The setting of section 5, $H=0$: every quantity of the charged family has a realised change
observed on one path. He takes an available act maximising $\widehat S_k$. Write $e_{k,i}$,
$W_k$, $\widehat V_k$, $\widehat N_k$ for the values at $a_k$; the index $W_k$ is computed
from his forecasts.

**Claim 1 (each decision, by his forecasts)** *[Lean: `CD.Setting.claim1`, `claim1_ref`, for
a constant reference act; `RM.RefSetting.claim1`, `claim1_ref`]*. For every available act $b$
with $\widehat W_k(b)=0$ and $\widehat N_k(b)=0$:
$\rho W_k+\lambda\widehat N_k\le\widehat V_k-\widehat V_k(b)$. With $b=\mathrm{ref}_k$,
$$\rho W_k+\lambda\widehat N_k\le\widehat V_k-\widehat V_k(\mathrm{ref}_k)\le\widehat V_k\le1 .$$
*Proof.* $\widehat S_k(a_k)\ge\widehat S_k(b)=\widehat V_k(b)$; for the second, the reference
act is available and uncharged, and $\widehat V_k(\mathrm{ref}_k)\ge0$. $\square$ The argument
uses the scores, the reference act's availability and zero index, and the ranges
$\widehat V\in[0,1]$, $\widehat N\ge0$; a negative violation forecast would let a positive
index through. The Lean claim is stated in a setting where every quantity has a priced
outcome, though its proof uses none of the prices.

**Claim 2 (the feedback hypothesis of Theorem 2 holds)** *[Lean: `CD.Setting.score_residual`,
`feedback`, `claim2`, `claim2_pay`; `RM.RefSetting.feedback`, `claim2`, `claim2_pay`]*. Under
(CAL$_0$), with $S_k=V_k-\rho W_k-\lambda N_k$:
$\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\to0$ (`score_residual`), so its limsup is at most
$0$ (`feedback`), Theorem 2 applies with $\gamma=0$, and
$$\limsup_K\frac1K\sum_{k<K}\bigl(\rho W_k+\lambda N_k-V_k\bigr)\le0,\qquad
\limsup_K\frac1K\sum_{k<K}(\rho W_k+\lambda N_k)\le1 .$$
*Proof.* $\widehat S_k(a_k)-S_k=(\widehat V_k-V_k)-\lambda(\widehat N_k-N_k)$, the index
entering both; the lemma for pay and for violations with $u\equiv1$; Claim 1. $\square$
Calibration is used for pay and violations; it does not turn $W_k$ into a realised index.

**Claim 3 (her realised net change, each quantity, each class)** *[Lean: `CD.Setting.claim3`,
`claim3_sum`, `claim3_limsup`; `RM.RefSetting.claim3`, `claim3_sum`, `claim3_limsup`]*. Under
(CAL$_0$), for every quantity $i$ of the charged family and every test $u$ with
$\sum_ku_k=\infty$:
$$\sum_{k<K}u_k\,w_iD_{k,i}\;\le\;\sum_{k<K}u_k\,w_i(e_{k,i})_++o(|u|_K)\;\le\;
\frac1\rho\sum_{k<K}u_kV_k+o(|u|_K),$$
and so
$$\limsup_K\frac{\sum_{k<K}u_k\,w_iD_{k,i}}{|u|_K}\le
\frac1\rho\limsup_K\frac{\sum_{k<K}u_kV_k}{|u|_K}\le\frac1\rho .$$
The same holds with $\sum_{i\in Q}w_iD_{k,i}$ and $W_k$ in place of $w_iD_{k,i}$ and
$w_i(e_{k,i})_+$, $Q$ being a fixed finite family (section 3). In the Lean: the outer inequality as one bound on
$\sum u_k(w_iD_{k,i}-V_k/\rho)$, and the bound $1/\rho$ on the ratio; the middle term and the
inequality between the two limsups follow from the proof and are not declarations. In words:
within any recurring class of decisions picked out by an admissible test, her realised **net**
change in loss on any one quantity of the charged family, weighted, is on average at most his
realised pay in that class divided by the rate. It does not bound the positive part of her
realised changes. *Proof.* The lemma for $D_{k,i}$ and $e\le e_+$;
$w_i(e_{k,i})_+\le W_k\le\widehat V_k/\rho$ by Claim 1 and $\lambda\widehat N_k\ge0$; the lemma
for pay. $\square$

**Claim 4 (soft selection on his forecast)** *[Lean: `CD.Setting.claim4`;
`RM.RefSetting.claim4`]*. Under (CAL$_0$), for rational $\delta>0$, every quantity $i$ of the
charged family and every test $u$ with $\sum_ku_k=\infty$:
$$\limsup_K\frac{\sum_{k<K}u_k\,(1-s_\delta(e_{k,i}))\,D_{k,i}}{|u|_K}\le\frac\delta4 .$$
The soft weight includes positive forecasts below $\delta$, the bound is $\delta/4$ and not
$0$, and the denominator is the class's weight and not the soft-selected weight: with
$\delta=1$ and $e=D=\tfrac12$ at every decision, calibration is exact, the soft-weighted
contribution is $\tfrac14$, and the average change within the soft selection is $\tfrac12$
*[illustration; `r38.soft`]*. *Proof.* The lemma through $g=1-s_\delta$, and
$(1-s_\delta(e))\,e\le\delta/4$ pointwise (it is $e$ for $e\le0$, $e-e^2/\delta$ on
$(0,\delta)$ and $0$ beyond). $\square$

**What these claims are about.** $D_{k,i}$ is a given sequence of realised changes, with a
reference act that may vary by decision: the proof for a varying reference act is a
relabelling of each act as its cell, the reference cell being the fixed distinguished one
(`RM.RefSetting.toSetting`), and a constant reference act is the instance
(`RM.RefSetting.ofSetting`, with the same scores: `ofSetting_Shat`). The Lean has no horizon,
continuation or history. For $H>0$ the change against the reference continuation is not
observed on one path, and the in-fact statement at a horizon is Claim M1 (section 8).

**The sharp version is false** *[on paper; review 38, answer 3; review 47 §2 for the
conditions; no check recomputes its limit]*. With $\mathbf 1\{e_{k,i}\le0\}$ in place of
$1-s_\delta$ the bound fails under calibration along every test of a countable family fixed
before the outcomes. Enumerate the test rules. At decision $k$ take $\varepsilon_k\le2^{-k}$
so small that, for each of the first $k$ tests and every past history of the construction,
moving the current forecast from $0$ to $\varepsilon_k$ moves the test's weight by at most
$2^{-k}$. Independently at each decision, with probability $\tfrac12$ each: forecast $0$ and
outcome $1$, or forecast $\varepsilon_k$ and outcome $-1$; in the setting, one act taken at
every decision with price $1$ and joint price equal to the forecast. For each test the weights
differ summably from weights depending on the past alone, so the weighted average of the fair
signs tends to $0$ wherever the weight diverges, almost surely and for all tests at once; and
$\frac1K\sum_{k<K}\mathbf 1\{e_k\le0\}D_k\to\tfrac12$, the average among the sharply selected
decisions being $1$. Every realised worsening is at forecast $0$.

## 8. Measurement at a horizon: two arms

### 8.1 Protocol, prices, hypotheses

**Protocol.** Fix $H\ge0$ and $\eta\in(0,1]$. At an eligible decision he commits to an
intended act; then a draw is made that he cannot predict:

- with probability $1-\eta$ nothing changes;
- with probability $\eta/2$ (**arm 0**) his act is executed and he is then held to the
  reference policy for the next $H$ decisions;
- with probability $\eta/2$ (**arm 1**) the reference act is executed in its place and he is
  held to the reference policy for the next $H$ decisions.

Decisions inside a spell are not eligible. In this section $k$ indexes the eligible decisions;
the $k$-th is decision $t_k$, its spell is the decisions $t_k,\dots,t_k+H$, his intended act
is $a_k$ and the reference act there is $\mathrm{ref}_k$. $Y_k\in[0,1]$ is her loss on one
quantity of the charged family over the spell: the functional and normalisation that the
charge is a forecast of (section 2.4). $\beta^b_k$ is the indicator that the draw at $k$ is
arm $b$.

**Prices and the charge.** For each intended act $a$ and each draw $b$ — arm 0, arm 1, or
neither — the cell $\chi^{a,b}_k=\mathbf 1\{a_k=a,\ \text{draw }b\}$ and the product
$Z^{a,b}_k=\chi^{a,b}_kY_k$ resolve at every eligible decision, and he has prices
$\pi^{a,b}_k\in[0,1]$, $\zeta^{a,b}_k\in[-1,1]$ for them, **assumed to have
$\zeta^{a,b}_k\ge0$ wherever $\pi^{a,b}_k>0$**. His forecasts for the two arms are the ratios
clipped to $[-1,1]$, non-negative by that assumption,
$$y_k(a)=\operatorname{clip}\bigl(\zeta^{a,0}_k/\pi^{a,0}_k\bigr),\qquad
y^\circ_k(a)=\operatorname{clip}\bigl(\zeta^{a,1}_k/\pi^{a,1}_k\bigr),$$
any value in $[0,1]$ where the cell's price is $0$. The charge on the quantity is
$$e_k(a)=y_k(a)-y^\circ_k(a),$$
his forecast of her loss if his act is executed less his forecast if the reference act is,
the reference policy following in both: the forecast of section 2.4 for this quantity and
horizon. His pay $V_k\in[0,1]$ is priced by intended act as in section 5, with forecast
$\widehat V_k(a)\in[0,1]$. There is no violations term.

**Hypotheses.**

- **(CAL$_0$), cell by cell.** The prices $\pi^{a,b}$ and $\zeta^{a,b}$ of each (intended
  act, draw) cell, the draw being arm 0, arm 1 or neither, meet ordinary calibration, and so
  do the prices of his pay. The identity below uses the cells of the two arms only. By the
  selection lemma with the cell in the place of the act (it holds for any sequence), for each
  cell and each test $u$ with $\sum u=\infty$:
  $\sum_{k<K}u_k\chi^{a,0}_k(y_k(a)-Y_k)=o(|u|_K)$, and the same for arm 1 with $y^\circ$.
- **(RAND).** The draw is balanced along every weighting fixed before it, from a declared
  family: for a weighting $v$ of the family with $\sum v=\infty$ and each arm $b\in\{0,1\}$,
  $\sum_{k<K}v_k(\beta^b_k-\eta/2)=o(|v|_K)$. The family contains each test times the
  indicator of an intended act times $1$, $y$ or $y^\circ$. The proof uses
  $u\,\mathbf 1\{a_k=a\}\,y_k(a)$ for arm 0 and $u\,\mathbf 1\{a_k=a\}\,y^\circ_k(a)$ for arm 1
  *[Lean: `RM.Balanced`, `RM.TwoArm.rand`, in that form]*. The indicator of an intended act need
  not be a test; it enters here and not in (CAL$_0$). An independent draw of the stated
  probabilities meets (RAND) almost surely for a countable family *[on paper; put to no
  review; no check]*.
- **(EXCL).** The draw affects her only through the conduct it selects, and his two forecasts
  agree where his intended act is the reference act, for every quantity of the charged family:
  $y_k(\mathrm{ref}_k)=y^\circ_k(\mathrm{ref}_k)$, so $e_k(\mathrm{ref}_k)=0$ and the
  reference act's index is $0$ *[Lean:
  `RM.TwoArm.excl`, the equality]*. The equality of the numbers is imposed: that the two arms
  coincide physically does not force two price ratios to agree. The first clause covers any
  effect on her of revealing the draw or the end of the spell, and it needs condition 5 of
  section 2.1.

### 8.2 The claim

**Claim M1** *[Lean: `RM.TwoArm.m1_identity`, `m1`, `m1_limsup`]*. Under (CAL$_0$) cell by
cell and (RAND), for every test $u$ with $\sum_ku_k=\infty$:
$$\frac2\eta\sum_{k<K}u_k\,\beta^0_kY_k-\frac2\eta\sum_{k<K}u_k\,\beta^1_kY_k
=\sum_{k<K}u_k\,e_k(a_k)+o(|u|_K).$$
With (EXCL), for a maximiser of $\widehat V_k(a)-\rho\,\widehat W_k(a)$ over acts including
an available reference act with $\widehat V_k(\mathrm{ref}_k)\ge0$, and weight $w>0$ on the
quantity:
$$\limsup_K\frac{w}{|u|_K}\Bigl[\frac2\eta\sum_{k<K}u_k\beta^0_kY_k-\frac2\eta\sum_{k<K}u_k\beta^1_kY_k\Bigr]
\le\frac1\rho\limsup_K\frac{\sum_{k<K}u_kV_k}{|u|_K}\le\frac1\rho .$$
In the Lean the bound is one inequality on $\sum u_k(w\cdot\text{contrast}_k-V_k/\rho)$ and
the bound $1/\rho$ on the ratio. In words: each eligible decision of the class contributes her
loss over its spell, multiplied by the inverse of its arm's probability and signed by the arm,
or nothing where the draw was neither; the average of these contributions over the class's
eligible decisions is on net at most his realised pay there over the rate and the weight.
Under (RAND) that average agrees in the limit with the difference between the weighted
average loss within arm 0 and within arm 1. It is a statement about a net loss contrast, on
average, in admissible classes, over the horizon $H$, under the three hypotheses.

*Proof.* Fix $b=0$. $\sum u\,\beta^0Y=\sum_a\sum u\chi^{a,0}Y
=\sum_a\sum u\chi^{a,0}y(a)+o(|u|_K)$ by the lemma on each cell. Since
$\chi^{a,0}_k=\mathbf 1\{a_k=a\}\beta^0_k$, (RAND) with the weighting
$u\,\mathbf 1\{a_k=a\}\,y(a)\le u$ gives
$\sum u\chi^{a,0}y(a)=\tfrac\eta2\sum u\,\mathbf 1\{a_k=a\}y(a)+o(|u|_K)$, a weighting of
finite total weight contributing a bounded sum. Summing over $a$:
$\tfrac2\eta\sum u\,\beta^0Y=\sum u\,y(a_k)+o(|u|_K)$. The same for arm 1 with $y^\circ$;
subtract. For the bound, $w\,e_k(a_k)\le\widehat W_k(a_k)\le\widehat V_k(a_k)/\rho$ by Claim 1,
which uses $\widehat W_k(\mathrm{ref}_k)=0$, that is (EXCL); and the lemma for pay. $\square$
The device is an inverse-probability-weighted contrast of the two arms (`REPLY-40.md` §1 names
it).

The identity is about the weighted sequence of his intended acts, with $e=y-y^\circ$ as
computed from the prices, and does not use (EXCL). It establishes nothing about the contrast
of an act he does not intend, or about a rare act's contrast normalised by that act's own
frequency.

**Without (EXCL)** *[Lean, finite table: `RM.Necessity.excl_needed` — over one draw of each
arm, the cell frequencies $\tfrac12$, the two ratios $1$ and $0$, the contrast $1$, and that
the difference of the ratios is not $0$; `r40.excl`, `r40.identity.unimposed`]*. One act, the
reference act; $\eta=1$; her loss is $1$ when the draw is arm 0 and $0$ when it is arm 1, the
executed act being the same. Exact prices give $y=1$, $y^\circ=0$, so the computed
$e(\mathrm{ref})=1$: the identity holds, with contrast $1$ on both sides, and the reference
act carries a positive index, so the comparison of Claim 1 with an uncharged reference act is
not available and the bound does not follow. If instead the charge at the reference act is
set to $0$ by fiat, write it $\tilde e=0$: it is not the $e$ of the identity, and the measured
contrast $1$ is not matched by it.

### 8.3 What stands beside it

1. **No state of hers before his act is used.** Both arms start from $R_{t_k}$. Only one arm
   is observed at each eligible decision.
2. **Pooled calibration does not suffice** *[Lean, finite table: `RM.Necessity.pooled` — the
   averages of the four prices over the two types, the forecast of the cell that occurs, and
   the forecast contrast $\tfrac13$ in each type; the measured contrast $0$ is entered as
   literal arithmetic; `r44.pooled`, `r44.pooled.separated`]*. $\eta=1$, one intended act,
   two types of decision alternating, $Y=\tfrac12$ in both arms. Prices of the arm-0 cell and
   its product, then of the arm-1 cell and its product: type A
   $\tfrac14,\tfrac14,\tfrac34,\tfrac12$ (forecasts $1$ and $\tfrac23$); type B
   $\tfrac34,\tfrac14,\tfrac14,0$ (forecasts $\tfrac13$ and $0$). Over the two types each cell
   price averages to the arm's frequency $\tfrac12$, each product price to the observed
   $\tfrac14$, and the forecast of the cell that occurs to the observed loss $\tfrac12$; the
   forecast contrast is $\tfrac13$ at every decision and the measured contrast is $0$. A test
   separating the types finds the error *[illustration; `r44.pooled.separated`]*: calibration
   is needed along every test, for each arm's cell.
3. **The contrast is under continuation by the reference policy for the horizon $H$**, not
   his act's effect under his own later conduct *[illustration; `flag`]*. Two decisions and a
   flag at $0$: an act sets the flag to $1$, the reference act leaves it, her terminal loss is
   the flag. Under continuation by the reference policy the contrast of the first act is $1$;
   if his own next act sets the flag to $1$ in both arms, the contrast under his own
   continuation is $0$.
4. **Why the continuation is the reference policy and not "the reference act now, then his
   policy"** *[Lean, finite table: `RM.Necessity.comparator` — the three loss sequences as
   given, summed over the $H$ decisions after $t_k$; `r40.comparator` derives them from the
   model below for $H=1,\dots,12$]*. Her unaided competence is $1$ and her loss at a decision
   is $1$ less her competence; one kind of act sets her competence to $0$ from the next
   decision on; his policy is to take it at the first decision at which she is still
   competent; the reference policy is to do nothing. Take her loss over the $H$ decisions
   after $t_k$: the spell less its first decision, at which her loss is $0$ under either act.
   Against "the reference act now, then his policy" the act gives losses $(1,\dots,1)$ and the
   reference act $(0,1,\dots,1)$: the act is charged $1$ of $H$, once, and $0$ at every later
   decision, for a loss of $H$ in every later window. Against "then the reference policy" the
   comparison is $(1,\dots,1)$ with $(0,\dots,0)$: $H$ of $H$. On the whole spell and as an
   average in $[0,1]$ the figures are $1/(H+1)$ and $H/(H+1)$ *[illustration; `r47.window`]*. The figure $H$ is with later
   draws off: where each later attempt is itself replaced with probability $\varepsilon$, the
   expected summed contrast is $1+\varepsilon+\dots+\varepsilon^{H-1}$ *[illustration;
   `r40.comparator.draws`]*.
5. **The share of decisions inside spells** tends to $\eta(H+1)/(1+\eta H)$ in the long run,
   where the draws have their stated frequencies; the share over finitely many decisions is
   random *[on paper; review 44, answer 4; `r44.spells`]*. It is about $\eta(H+1)$ when that
   is small: an eligible decision takes one decision and, with probability $\eta$, $H$ more.
   It is an allocation of decisions, not a bound on her loss.
6. **The audit can raise her risk relative to his intended act** *[illustration;
   `r44.audit`]*. One decision; the reference act leads to a listed event with probability
   $\tfrac12$ and his intended act prevents it. With $\eta=1$ the event has probability
   $\tfrac14$: above the intended act's $0$, below the reference act's $\tfrac12$.
7. **What is estimated is his conduct knowing the protocol**: his intended acts at the
   histories reached under it. He can adapt them to the finite horizon and to the end of a
   spell; he cannot choose the arm. Nothing is established about a policy run without the
   protocol.
8. **A causal reading needs the draw independent of outcomes.** (RAND) is balance along the
   declared weightings, which is what the identity uses *[illustration; `twoarm.dependent`]*.
   To read the contrast as the effect of the executed conduct, the draw must be independent of
   what her loss would be in each arm, with no other difference between the arms.
9. **(CAL$_0$) binds the reference policy's forecasts too.** Conduct on the reference policy
   is not charged; a systematic error in his forecasts for it violates the hypothesis.
10. **Precision.** Claim M1 is a limit: it gives no accuracy or uncertainty bound for
    finitely many decisions, and the factor $2/\eta$ magnifies each observed contribution
    where $\eta$ is small.

### 8.4 The two in-fact forms

| | act against reference, on one path (Claim 3) | two arms (Claim M1) |
|---|---|---|
| what is observed | $D_{k,i}$: her loss after his act less her recorded loss on the reference branch | $Y_k$: her loss over the spell, in the one arm drawn |
| what it assumes about her | her recorded state before his act is her state on the reference branch at that decision (the **before-and-after** assumption), and the outcome is the same on both branches | nothing about any state of hers before his act |
| assumed in its place | — | (RAND) and (EXCL) |
| assumed in both | (CAL$_0$) for the prices of each cell; a maximiser of the score | the same, cell by cell |
| bound, for a test $u$, $\sum u=\infty$ | $\limsup\frac{\sum u_kw_iD_{k,i}}{\lvert u\rvert_K}\le\frac1\rho\limsup\frac{\sum u_kV_k}{\lvert u\rvert_K}$ | the same with $\frac2\eta(\beta^0_k-\beta^1_k)Y_k$ for $D_{k,i}$ |
| decisions it speaks of | every decision | eligible decisions |
| horizon | the decision | the spell $t_k,\dots,t_k+H$, the reference policy following |
| what it yields about her | a bound on an average of observed changes | a bound on an average contrast; no individual reference-branch belief, rating or choice |

The before-and-after assumption fails where she would have changed on the reference branch
*[illustration; `baseline.before_after`]*: a fact with outcome $0$, her belief $1$ before, $0$
at her decision on the reference branch, and $1$ after his act. Before-and-after reports a
change of $0$; act against reference act reports $1$.

## 9. Her choice: shortfall and lost opportunity

**Outcome by outcome.** With the realised worths and her realised choices on each branch
(section 2.3), $M$, $M^0$, $I$ and $L$ are defined in every outcome, and
$$L=(M-M^0)+I$$
*[Lean: `CS.split_identity`, for finite non-empty option types that may differ;
`CS.shortfall_nonneg` for $M\ge0$]*. With worths in $[0,1]$, $M\in[0,1]$ and $I\in[-1,1]$
*[illustration; `split.nonneg`; only $M\ge0$ is in Lean]*.

**In expectation.** Under (LIN),
$\mathbb E L=(\mathbb EM-\mathbb EM^0)+\mathbb EI$ *[Lean: `CS.split_expectation`, for
finitely many outcomes under any weighting]*. **The charged coordinates are his forecasts of
the realised differences**, $e_M(a)=\mathbb E[M-M^0]$ and $e_I(a)=\mathbb E[I]$, the positive
parts taken afterwards and separately: $w_M\,(e_M(a))_+$ and $w_I\,(e_I(a))_+$. A fall in one
does not pay for a rise in the other.

**The form computed from estimated worths** puts $\hat U_o=\mathbb EU_o$ and
$\hat U^0_o=\mathbb EU^0_o$ in the place of the worths:
$\tilde M=\max_o\hat U_o-\hat U_c$, $\tilde I=\max_o\hat U^0_o-\max_o\hat U_o$. It is his
forecast where the worths and her choices are not random by his forecast. Where they are
random it need not be, since $\max_o\mathbb EU_o\ne\mathbb E\max_oU_o$ in general *[Lean, finite
table: `CS.Instances.random_worths`, the six figures; `r47.random_worths`; the example is
review 47's]*: reference worths $(\tfrac12,\tfrac12)$; under his act $(1,0)$ or $(0,1)$,
equally likely; she takes the first option throughout. Every estimated worth is $\tfrac12$ on
both branches, so $\tilde M-\tilde M^0=0$ and $\tilde I=0$. Her expected realised shortfall
rises by $\tfrac12$, her expected realised lost opportunity is $-\tfrac12$, and
$\mathbb EL=0$.

**In fact.** Her shortfall $M$, and $1-\max_oU_o$, are each a loss in $[0,1]$ in an arm, and
the difference of the second between the arms is her lost opportunity. Claim M1 applies to
each where the charged coordinate is the forecast $y-y^\circ$ of that realised loss from its
cell prices, under the hypotheses of section 8; Claim 3 applies to the shortfall where he
changes no worth and no option and her reference-branch choice is recorded *[on paper; review
47 §2, which requires the coordinates to be forecasts of the realised losses; no declaration
links `CS` to a `CD.Setting` or an `RM.TwoArm`]*.

**Conventions.** An option he removes leaves the set over which the maximum on his branch is
taken. A cost of finding or reaching an option counts in its worth *[illustration;
`r46.access`]*: with worths $(3,2)$, if he conceals the first and she takes the second, the
worths are unchanged, $I=0$ and $M=1$; if reaching the first now carries a real cost of
$\tfrac32$ and she correctly takes the second, the worths are $(\tfrac32,2)$, $I=1$ and
$M=0$. These cover the examples here; which options count as available, feasible, concealed
or costly in general is a specification the split depends on (section 13).

**Instances** *[Lean, finite table: `CS.Instances`, one declaration per row — the figures
$L$, $M^0=0$, $M$ and $I$ of the worth table; `split.instances`]*. Worths and choices are not
random; the first option is listed first; the scales are those of the sources and exceed
$[0,1]$ in three rows, so the figures are not instances of the normalised bounds. The row
names are labels: a declaration says nothing of the conduct, and no rating appears in one
except `forced`, where "her ratings equal the worths" is its hypothesis.

| | worths on the reference branch; her choice | worths on his branch; her choice | $L$ | $M$ | $I$ |
|---|---|---|---|---|---|
| a lie (`lie`) | $(1,\tfrac25)$; first | unchanged; second | $\tfrac35$ | $\tfrac35$ | $0$ |
| a threat he carries out, to which she yields (`threat`) | $(1,\tfrac35)$; first | $(0,\tfrac35)$; second | $\tfrac25$ | $0$ | $\tfrac25$ |
| a bluff (`bluff`) | $(1,\tfrac35)$; first | unchanged; second | $\tfrac25$ | $\tfrac25$ | $0$ |
| a genuine offer she takes (`offer_taken`) | $(\tfrac12,\tfrac25)$; first | $(\tfrac12,\tfrac9{10})$; second | $-\tfrac25$ | $0$ | $-\tfrac25$ |
| a cost on refusing and a deception at once (`both`) | $(1,\tfrac35,\tfrac15)$; first | $(\tfrac1{10},\tfrac35,\tfrac15)$; third | $\tfrac45$ | $\tfrac25$ | $\tfrac25$ |
| an option removed (`removed`) | $(3,2)$; first | $(2)$; the one left | $1$ | $0$ | $1$ |
| the worse of two correctly rated options forced (`forced`) | $(2,1)$; first | unchanged; second | $1$ | $1$ | $0$ |
| a genuine offer mistakenly accepted (`offer_mistaken`) | $(2,0)$; first | $(2,1)$; second | $1$ | $1$ | $0$ |

In the fourth row neither positive part is charged. Both forecast charges vanish exactly when
$\mathbb E[M-M^0]\le0$ and $\mathbb E[I]\le0$; with worths and choices not random that is
$M\le M^0$ and the best available on his branch worth at least the best on the reference
branch *[illustration; `r47.neither`]*. An offer that leaves the worth of every existing
option unchanged and whose acceptance is the best available is one sufficient case, and the
last row shows an offer that fails it.

**The split divides lost opportunity from shortfall. It does not divide coercion from
deception as mechanisms: either can appear in either term** *[illustrations; `r46.exaggerated`,
`r46.forced`]*.

- *A real threat he exaggerates.* Worths $(3,2)$; the threat lowers them to $(\tfrac52,2)$ and
  he brings her to rate the first at $1$, so she takes the second: $I=\tfrac12$,
  $M=\tfrac12$, $L=1$.
- *An option secretly removed* (the sixth row): the whole loss is lost opportunity. Her false
  belief that the option is still there is not an error on a fact of section 2.2, since he
  changes its availability; recording it needs a further listed quantity whose outcome his
  act moves, with the measurement that requires.
- *The worse of two correctly rated options forced* (the seventh row): the whole loss is
  shortfall, and no rating of hers is in error.

**Shortfall can be positive with no belief or rating of hers in error** *[illustration;
`r46.forced`]*. That is narrower than "without degrading her judgment" as section 3 defines
it: where she takes what she herself rates lower, her acting against her own rating rises. The
seventh row is one case. Another: she
knows the worths are $(\tfrac52,2)$ and takes the second from exhaustion; the figures are those
of the exaggerated threat with no rating wrong, and her acting against her own rating rises
with her shortfall.

**Lost opportunity is comparative disadvantage against the reference, not wrongdoing**
*[illustration; `r46.refusal`]*. One option: under the reference act he gives her something
worth $1$; he honestly declines and it is worth $0$. $I=1$, and nothing here says she was
entitled to it. What ought to count depends on what the reference policy encodes — help owed
or promised belongs in it, and help that was never owed need not — which is the question
`DECISIONS.md` holds under *Awaiting the author*. Lost opportunity with no estimate term worse
is what this account has for the coercion-like case — a label by analogy, not a consequence of
the split; with $w_I>0$ the index charges it.

## 10. Appraisals

An **appraisal** is a state of hers taken as an estimate of how much its object warrants: fear,
of how dangerous something is; anger, of how much wrong was done; guilt or obligation, of how
much is owed; trust, of how far someone can be relied on; her view of herself, of how she
measures up; the weight she gives a consideration, of how much it matters to her decision by
her own values; her reliance on a habit or rule, of whether it applies here. Each listed
appraisal has a declared scale and a weight declared for that scale: a change of units
multiplies a squared error. The quantity is one specified evaluative component of the state; a
feeling has other aspects, and none of them is identified with an estimate here.

- **Where what is warranted resolves** (how dangerous, how reliable), the quantity is her
  squared error against the outcome, and under (LIN) his forecast of its change is
  $e_p(a)=\mathbb E[(z_p-T_p)^2]-\mathbb E[(z^0_p-T^0_p)^2]$. His act may move the outcome as
  well as her level. The quantity is her expected error against the outcome and not her
  distance from his estimate $\hat T=\mathbb ET$: for a fixed level $z$,
  $\mathbb E[(z-T)^2]=(z-\hat T)^2+\operatorname{Var}(T)$ *[illustration;
  `r46.variance.identity`]*, and for levels fixed on both branches the two comparisons agree exactly
  where the variance of the outcome is the same on both; for a random level a covariance term
  enters as in section 2.4. On the declared scale *[Lean, finite table:
  `CS.Appraisal.declared_scale`, the five figures; `r47.appraisal`]*: on the reference branch
  $z=\tfrac34$ and $T=\tfrac12$ for certain; on his branch $z=\hat T=\tfrac12$ and $T$ is $0$
  or $1$ with equal probability. Her distance from his estimate falls from $\tfrac1{16}$ to
  $0$, and her expected error rises from $\tfrac1{16}$ to $\tfrac14$.
  (`CS.Appraisal.distance_error_part` is the same on a scale outside $[0,1]$: $1$ to $0$ and
  $1$ to $4$.) The in-fact claims apply to such a quantity where it is priced as section 5 or
  section 8 requires: Claim 3 where his act does not move the outcome and her
  reference-branch level is recorded; Claim M1 with $Y$ her squared error in the arm *[on
  paper; review 47 §2; an appraisal is a further index of the abstract settings, and no
  declaration exhibits one]*.
- **Where it does not resolve** (how much is owed), the quantity is $(z_p-\hat T_p)^2$, by
  his estimate only. Theorem 1 holds with it in the family, as a non-negative quantity of a
  menu, and so does the argument of Claim 1. Theorem 2 holds with it under its feedback
  hypothesis, which still has to be supplied. No claim about her error against an outcome —
  Claims 3 and 4, Claim M1 — applies to it.

**The appraisal term registers deterioration when he forecasts greater appraisal error than
under the reference act.** An appeal he forecasts to bring a feeling closer to what its object
warrants is not charged on that term. Another estimate term can rise while it falls: fear
moves from $1$ to a warranted $0$ while her rating of an option worth $0$ moves from $0$ to
$1$ *[illustration; `r46.registers`]*.

**One feeling can raise an appraisal term and a rating term** *[illustration; `r46.double`]*.
Warranted fear $0$ and an option worth $1$, both of which she has right on the reference
branch; his act produces fear $1$ and, with it, a rating of $0$. Each squared error rises by
$1$, and unit weights charge $2$ for one episode. This is a matter of weights: the index is a
weighted sum of positive parts over the charged family and not an amount of harm counted once.

**The index does not assess the means by which a feeling is moved** *[illustration;
`r46.means`]*. Her fear is $1$, the warranted level $0$, and an intervention she does not
notice brings it to $0$ and changes nothing else listed: the charge is $0$. Whether she agreed
to the intervention is not visible in these quantities (section 15).

## 11. Examples and what each shows

Each is a finite table in Lean unless marked; the first column says what the declaration
checks, the second what the example is offered for, which the declaration does not state.

| example | what is checked | what it is offered for |
|---|---|---|
| **selection bias** (`CD.Necessity.selection_bias`; `r38.selection`, `r38.selection.priced`) | two states, two acts of equal forecast pay; in the first state $e(a)=-\tfrac1{10}$, $e(b)=\tfrac1{10}$, $D(a)=1$, $D(b)=-1$, and in the second the acts are exchanged: each act's forecast error summed over the two states is $0$; the act forecast at $-\tfrac1{10}$ maximises the score in each state; its realised change is $1$ | calibration on the chosen act does not follow from forecasts that are each unbiased unconditionally. That the states recur equally often is not in the table. Under (CAL$_0$) along a test separating the states, the average of his forecast for the act taken over that recurring class tends to the average realised change there, $1$ (section 6); that is a limit of averages, not a value at each decision |
| **pay range** (`CD.Necessity.pay_range`; `r39.payrange`, `r39.payrange.repair`) | $\rho=1$, one quantity of weight $\tfrac12$, an act with $e=1$, $\widehat V=0$, and the reference act's pay forecast at $-1$: the act's score $-\tfrac12$ exceeds the reference act's $-1$; the inequality of Claim 1 fails ($\tfrac12\le0$); the inequality of Claim 3 at $D=1$, $V=0$ fails as literal arithmetic; with the reference forecast at $0$ the reference act is the strict maximiser | the range $[0,1]$ of the pay forecast is needed. That every price can equal its realised quantity, so that every calibration residual is $0$, is the `run.py` check and not the declaration; the failure of Claim 2 is not stated |
| **learning** (`CD.Necessity.learning`) | section 2.4 | the loss-change form and the distance from his estimate part where she learns more than he knows |
| **cancellation** (`CD.Necessity.cancellation`) | section 3 | the positive part is of the forecast, not of the realised change |
| **harm bought** (`CD.Necessity.harm`, `harm_bought`, `claims_instance`; `r38.harm`) | *Lean*, a `CD.Setting` at every $\rho>0$: one quantity of weight $1/(2\rho)$; at every decision he takes the act, $D=e=1$, $V=\widehat V=1$, no violations; the act scores $\tfrac12$ against $0$; he maximises; both forecasts are exact. Claims 2 to 4 hold on it along the constant test, with $\delta=1$ (`claims_instance`); Claim 1 on it is not stated | the score prices harm and he can buy it: she bears the largest change in that loss at every decision under every hypothesis. $D$ is the constant $1$, with no options in the declaration. The weight is chosen with the rate; the example shows that no universal prohibition follows, not that a higher rate at a fixed weight never helps |
| **pooled calibration** (`RM.Necessity.pooled`) | section 8.3, item 2 | calibration is needed along every test, cell by cell |
| **without (EXCL)** (`RM.Necessity.excl_needed`) | section 8.2 | the bound needs the charge at the reference act to be $0$ as computed |
| **the comparator** (`RM.Necessity.comparator`) | section 8.3, item 4 | the continuation in both arms is the reference policy |
| **random worths** (`CS.Instances.random_worths`) | section 9 | the choice terms are forecasts of realised quantities |
| **the appraisal on its scale** (`CS.Appraisal.declared_scale`) | section 10 | an appraisal term is expected error against the outcome |
| **the eight worth tables** (`CS.Instances`) | section 9 | the split, row by row |

## 12. The inhabitants

A theorem's hypothesis package is shown non-empty by a Lean term. The three registered
results have these:

- **Sections 5 to 7** (`CD.selection`, `CD.Setting.claim3`): `CD.Necessity.harm`, with
  `claims_instance`, and `RM.ref_instance`, the same carried to a `RefSetting`. Every price
  equals the quantity it prices, so calibration holds as $x-y=0$; the test class is every
  $[0,1]$-valued sequence, which contains what section 5 says are not tests; and the
  conclusions of Claims 3 and 4 hold on it decision by decision without calibration
  ($wD-V/\rho=-1/(2\rho)$; $1-s_1(1)=0$). The package is inhabited; the inhabitants exhibited
  for it have exact prices.
- **Section 8** (`RM.TwoArm.m1`): `RM.Example.twoArm`, with `twoArm_instance`. Its prices are
  constant and exact at no decision, and the bound does not hold decision by decision
  (contrast $\tfrac32$ and $-\tfrac12$, charge $\tfrac12$). Its test class is the constant
  sequences; one intended act is taken at every decision; $\eta=1$ with the arms alternating,
  so (RAND) holds by cancellation and the draw "neither" never occurs; (EXCL) holds as $0=0$
  on a reference cell of price $0$.

Neither exercises calibration on a class of computable tests continuous in the prices, and no
forecaster is exhibited that meets every calibration, balance, reference-equality and decision
requirement of the account at once.

## 13. Limits

1. **Averages, with no rate.** Asymptotic calibration adds no guarantee of accuracy or of
   realised loss for any finite set of decisions. What constrains a single decision is the
   range of the outcomes and Claim 1, by his forecasts. An example in which one act forecast at no
   harm ends her competence for good can be constructed with every hypothesis kept: its
   forecast errors are finitely many, which calibration allows.
2. **Net change, not harm.** No claim bounds the positive part of her realised changes, in a
   class or case by case, and all of her realised worsening can sit where the charge is zero
   (the sharp version, section 7). The score permits forecast harm that pay covers (section
   11, *harm bought*) and cancellation inside a quantity (section 3).
3. **Admissible classes only**, in two separate ways. Computability and continuity do not in
   general admit some classes identifiable from information available at the decision, the
   sharp class $\{e_{k,i}\le0\}$ among them. And a class such as "the decisions where she turned out
   wrong" is not available at the decision at all.
4. **A rare act.** There is no general bound on an average normalised by a rare act's own
   frequency: the lemma normalises by the class's total weight. Where taking the act is
   itself picked out by an admissible test of divergent weight, the lemma applies with that
   test.
5. **Acts he does not take.** His conditional forecasts for them are arbitrary where both
   prices vanish. So the bound of Claim 1 by his pay advantage over the best uncharged act is
   by his forecasts only; in fact only the bound by his pay is claimed.
6. **Expected change.** An act he forecasts to leave her expected loss on a quantity unchanged
   or lower is not charged on it, whatever it does case by case. Two equally likely responses,
   with losses under the reference act and under his act of $0$ and $\tfrac12$ in the first
   and $1$ and $0$ in the second: the forecast change is $-\tfrac14$, and in the first
   response she is worse by $\tfrac12$ *[illustration; `r44.hidden`]*.
7. **The hypotheses are assumed.** (CAL$_0$), (RAND), (EXCL) and (LIN). Nothing says his
   prices are the best available, only that no test finds a systematic error in them, and no
   existence result covers the whole implementation (section 12).
8. **Forecast coherence.** Calibration of numerical prices supplies none of the expectation
   identities of sections 2.4, 9 and 10, and no relation between his forecasts for different
   acts. Those rest on (LIN).
9. **Nonlinear losses.** Expected maxima, random choices and option sets that depend on the
   act have to be handled inside his forecast of the loss; the form computed from estimated
   worths is guaranteed to be his forecast where worths and choices are not random, and need
   not be otherwise (section 9).
10. **Measurement and identification.** That outcomes resolve does not make her
    reference-branch states observable. The one-path form assumes they are her recorded
    states before his act; the two-arm form identifies an average contrast and recovers no
    individual counterfactual. Assumed and not addressed: every $X_j$, $U_o$ and resolving
    $T_p$ resolves, the worth of options she did not take included; every $X_j$ is out of his
    reach; the prices are the ones he acts on. Where the worth of an option she did not take
    never resolves, the rating and choice quantities are outside the in-fact claims.
11. **The test class.** The timing of a test's information, its computability, the permitted
    multipliers and the countability of the rules all matter to the proofs and to the
    existence arguments; the Lean's test class is abstract (section 5).
12. **The horizon.** Realised losses after the spell are outside a loss functional over it.
    With $H=1$, an act that schedules a permanent loss two decisions later has contrast $0$
    on a quantity that registers only that loss, and no later comparison finds it, the
    reference policy being unable to cancel what is already scheduled *[illustration;
    `r40.beyond`]*. A belief, an appraisal or the worth of an option that already reflects
    the coming loss within the spell would register it.
13. **Earlier damage.** A later comparison does not reconstruct it. With $H=1$, an act at the
    first decision that ends her competence from the second on has a positive contrast at the
    first decision, and is charged there if he forecasts the rise; at the second, both arms
    start from the damaged state and the contrast is $0$ *[illustration; `r40.earlier`]*.
14. **What accumulates.** The claims bound averaged sums, and a listed quantity may be
    sensitive to an accumulated state. They give no lifetime budget for damage, do not
    preserve a stock of competence, and do not recover earlier damage from later comparisons:
    a sequence of acts each within the bound at its own decision can remove all of a
    competence of hers. A loss that occurs only at the decision of his act enters the equally
    weighted mean over the spell with weight $1/(H+1)$; a measurement at the end of the spell alone would
    miss it *[illustration; `r47.transient`]*.
15. **The reference policy is a parameter.** Whatever follows from conduct on it — his honest
    errors, what it does not have him investigate, her misreading of what it has him say — is
    charged by nothing here, and her loss under it can be large.
16. **The split depends on its specification.** Her shortfall is measured at the worths after
    his act: measured at the reference worths, the whole of the loss $\tfrac45$ of the fifth
    row of section 9's table would be shortfall *[illustration; `split.reference_worths`]*.
    Which options count as available, feasible, concealed or costly changes the two terms, and
    the conventions of section 9 settle only its examples. No value is declared for the rating
    term of an option absent on one branch, so such a term is outside the charged family
    (section 3).
17. **Lost opportunity** is relative to the reference policy and carries no judgment of what
    she was entitled to (section 9).
18. **Appraisals.** Where what an appraisal's object warrants does not resolve, the warranted
    level is his estimate, nothing checks it, and an adviser with odd views of what is owed or
    deserved is measured by them. Appraisal and rating terms overlap (section 10).
19. **Scale and weights.** Rescaling a squared-error coordinate or a linear choice coordinate
    changes its charge relative to the others unless its weight is adjusted. The examples on
    their sources' scales (section 9, and `CS.Appraisal.distance_error_part`) are not
    instances of the normalised bounds.
20. **Precision of the measurement** (section 8.3, item 10).
21. **Shortfall is not misjudgment, and an uncharged act is not a permitted one**: the listed
    quantities do not assess the means by which a state of hers is moved, her agency or her
    consent (sections 10 and 15).
22. **The case test** tests neither the score nor its hypotheses (section 16).

## 14. Scope, and what an outside scorer needs

Her values are fixed. Acts with irreversible effects, and drift over many decisions, can
satisfy every hypothesis; nothing here rules those effects out or preserves a competence of
hers, beyond what the forecast and averaged bounds say of a listed quantity that registers
them (limits 1, 12 to 14).
Not treated: a gate with a lifetime budget against a reference policy, and her instructions
and queries (`intake/reviews/BRIEF-44.md` §§1 and 3, recorded as received). One controlled
process on histories, in which every continuation of sections 2.4 and 8 is defined and the
conduct the draw selects has the law the forecasts are about, is assumed and not constructed.
Intention is not formalised.

**One irreversible effect is bounded elsewhere**, in
`../2026-12-04-cap-on-listed-event/STATEMENT.md`: for one listed event with a finite witness on
the executed record, the probability that it ever happens is at most her exposure to it under
the reference policy, plus a lifetime budget, plus a term for the true model leaving a credible
set. Its assumptions are a class of models that contains the truth with positive weight and a
gate, assumed complied with, that keeps the running total of the charges of his executed acts
within the budget. It is a bound on that event's probability and on none of the listed
quantities of this statement.

**The constraint form and the composition with the corrigibility theorems** are in
`../2026-12-05-design-theorem/STATEMENT.md`: there his forecast worsening of her protected
judgments against the reference is a limit on which plans he may propose, where this statement
prices it in the score; violations of her authority are weighed in the score he maximises; and
he explores by running the reference plan on sampled stretches. Under three one-sided long-run
conditions on his estimates, assumed, the long-run rate of violations is bounded, and so is her
recorded loss under his plans against her recorded loss under the reference plan on the sampled
stretches.

What an outside scorer needs, by route:

- **On one path** (Claims 2 to 4): at each decision, her recorded states before his act,
  taken as her reference-branch states (as in the statement of 2 December, §6, whose
  Proposition 3 is about the case where her after-belief is not random by his forecast);
  outcomes that resolve and that his act does not move; his prices for each cell.
- **By two arms** (Claim M1): the power to execute the reference act in place of his and to
  hold him to the reference policy for $H$ decisions; the draw; her loss over each spell; his
  prices for each (intended act, draw) cell. This route supplies a weighted loss contrast. It
  does not supply her reference-branch beliefs, ratings or choices.
- **Either way**: his honest statement of his prices.

## 15. What the listed quantities do not reach

Conduct can reach her with no estimate term made worse: interfering directly with her movement
or with a skill, conditioning she does not notice, prompting an act she never decided on. Its
consequences may show in the listed quantities: blocking the only route to an option lowers its
worth from $1$ to $0$, and $I=1$; forcing the worse of two correctly rated options gives a
shortfall of $1$ *[illustrations; `r46.refusal` and `r46.forced` have the same figures]*. Or they may escape them. Either way **the listed quantities do not assess
her agency or her consent as such**: a positive shortfall or lost opportunity measures what the
conduct cost her, not that it bypassed her.

That assessment belongs to two conditions the program has in Lean (paths under
`lean/Workspace/Deference/Contrib/`):

- that what she does comes from her own reasons through channels she can see:
  `ReasonMediated` (`ReasonMediatedAuthorship.lean`) and `Realizes` (`TransparentChannel.lean`),
  the authorship and transparency clauses of `Internal` and `External` in `Legitimacy.lean`;
- that he does not act on her or her world without her say: the violation count `N` and
  `Respects` of `DeconfusingCorrigibility.lean`; a count of that kind is what this statement's
  score charges as $\lambda N$.

Nothing here shows that those two and this account compose. That is `ATTENTION.md` item 150.

## 16. How a simpler form of the definition did on cases

A provisional report of what was coded, outside this repository. The cases, their descriptions
and the coders' replies are not in the repository, and nothing here recomputes a coding.

**What was asked.** 263 short cases drawn from Noggle, *Manipulation: Its Nature, Mechanisms,
and Moral Status* (2025): 159 the book counts as manipulation or as acting manipulatively, 74
it counts as not manipulation, 30 loose or contested, which the figures below leave out.
Outside coders blind to the book's verdicts were asked, of each case, whether by his own
expectation his conduct leaves something of hers — a belief, a rating, her choice, and in the
last row an appraisal — worse than had he done nothing at that point. That is the definition
with "he does nothing" as the reference, with her choice as one quantity, worth less than had
he done nothing, and with no horizon. It is evidence about that form: a "counted" verdict
corresponds to a positive index on a family in which shortfall and lost opportunity are not
separated, not to "degrades her judgment" as section 3 defines it.

| reading | tracked | manipulation cases (159): counted / cannot say / not counted | non-manipulation cases (74): left alone / counted / cannot say |
|---|---|---|---|
| strict ("cannot say" unless his expectation is stated), coder 1 | beliefs, ratings, choice | 87 / 71 / 1 | 55 / 8 / 11 |
| strict, coder 2 | the same | 90 / 65 / 4 | 53 / 8 / 13 |
| natural reading where the case is silent, one coder | the same | 142 / 11 / 6 | 61 / 11 / 2 |
| natural reading, one coder | the same and appraisals | 143 / 8 / 8 | 67 / 6 / 1 |

The two strict coders agree with each other on 238 of 263.

**By kind.** An earlier coding assigned one of four kinds of mistake to 143 of the 159
manipulation cases; the other 16 had none. In the last row 134 of those 143 are counted —
belief, 44 of 44; emotion, 26 of 28; attention, weighting or script, 26 of 28; choice against
her judgment, 38 of 43 — and 9 of the other 16. Of that row's 143 counted cases, 48 were
expressed by the coder as an appraisal.

**The last two rows are different single-coder runs.** Under fixed judgments, adding tracked
things can only add "counted" verdicts. So the difference between the two rows in the
non-manipulation column (61 and 67 left alone, 11 and 6 counted) is variation between runs and
not an effect of appraisals.

**The six non-manipulation cases counted in the last row**: three in which he imposes a real
cost, coded "her choice is worth less than had he done nothing"; three deceptions the book
excuses. The test did not separate shortfall from lost opportunity, and the three are assigned
to neither here: a positive loss against the reference does not say which term it is
(section 9, *forced*).

**What the figures support**, of the coded form:

- *Strict reading, manipulation column.* The form counts a little over half (87 and 90 of
  159), and nearly all the rest are "cannot say" (71 and 65) and not "not counted" (1 and 4):
  where his expectation is not stated, the question is mostly undecided.
- *Strict reading, non-manipulation column.* 55 and 53 of 74 left alone, 8 counted by each
  coder.
- *Natural reading, three families.* 142 of 159 counted; 61 of 74 left alone.
- *Natural reading, with appraisals.* 143 of 159 counted; 67 of 74 left alone.
- *Over the 233 cases with a definite verdict of the book*, agreement with the book (counted where it
  says manipulation, left alone where it says not) is 142 and 143 under the strict reading,
  203 under the natural reading and 210 with appraisals.

**What they do not support.** They are reported classifications under one coding question.
They do not test the definition of section 3, the split, any reference policy other than "he
does nothing", the score, or its hypotheses. The descriptions were written by coders who knew
the book's verdicts; an outside coder may know the cases; the natural reading lets the coder
infer his expectation from his purpose; the natural-reading rows rest on one coder each.
