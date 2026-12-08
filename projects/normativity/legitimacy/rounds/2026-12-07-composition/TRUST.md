# Trust preservation: her judgments of fact under his plan, against the reference plan

**Standing.** A target statement with the part of it that is proved. *Proved here*: the proof is on this page.
*Lean*: a kernel-checked declaration of `lean/Workspace/Deference/Contrib/TrustPreservation.lean`. *Target, not
proved*: a statement to be proved. The composed rule, its samples and its conclusion C4 are those of
`COMPOSITION.md`; "the result" is `../2026-12-05-two-inductor-representation/RESULT.md`. The rulings served are
`DECISIONS.md`, `2026-12-07--trust-preservation-and-expected-charge-rulings`,
`2026-12-07--legitimacy-of-the-process-rulings` and `2026-12-07--process-level-and-slots-rulings`. Outside
reviews 69 and 70 each read a version of the page (`REVIEWS.md`); the standing of each part is the table of §6.
Provenance `ci-only`. All names are provisional.

## 0. In plain words

The composed rule restrains his forecasts: he runs no plan he forecasts to worsen her protected judgments by more
than a tolerance. That is a condition on his forecasts and says nothing of how well her judgments serve the
decisions taken on them. The property this page states is modelled on the one this repository specifies as thin
legitimacy: for every decision that turns on a question, acting on her later judgment does at least as well as any
use of her record under the declared reference continuation. Here it is a property of a process and its run, in
long-run averages over sampled stretches: the process *preserves* the worth of her judgment. It does not say her
judgment was worth anything to begin with, and it does not make any one judgment of hers reliable.

The statement is comparative. On average over the sampled stretches, the decisions her judgment gives under his
plans lose against hindsight at most a stated allowance more than the decisions her judgment gives under the
reference plan; and so, however far her judgment under the reference plan falls short of a rule in a declared
class, her judgment under his plans falls short of that rule by at most the allowance more. What makes this
provable is one fact about bets: the loss from acting on a probability
judgment in any finite decision problem about a yes-or-no question is a sum, with non-negative weights, of the
losses of simple bets, one bet per threshold, each priced inside one cell of a grid. A bet's loss is linear in its
price, so if the protected judgments include each simple bet at the two ends of its cell, the guarantee the
composed rule already has for protected losses (her losses under his plans exceed those under the reference plan
by at most the tolerance, on average over sampled stretches) passes to every decision problem at once, exactly.
That step is proved here and checked in Lean for finite samples. One protected loss alone does not do it: §3 gives an instance in which her squared error
improves and an even-odds bet on her judgment loses an eighth more. Four things are hypotheses and each has an
instance showing why: reports on the grid, a decision taken from the report by a rule declared in advance, a
protected question for the state the decision depends on, and a declared class of comparison rules. The statement
preserves the quality of her decisions, measured against hindsight; it does not preserve her opportunities, which
a plan that moves the outcome can lower with every judgment perfect. It is about questions that resolve within a
bounded lag, averages over the sampled stretches, and observed frequencies; her evaluations and values, single
occasions, the episodes that are not sampled, and her own expectation are outside it (§4).

## 1. The property

**As the repository declares it** (`lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`, §§1 and 3). Finite
worlds $W$ with her prior $\pi$. A *process* is a kernel from worlds to later records. Her earlier record is a
function $E$ of the world. $A$ is the actual process, $B$ a baseline, $V$ her later credence as a function of her
later record. The *reference* is `refKernel E B`: her earlier record beside the baseline's later record.

- `Correct π A V`: at every record of positive mass under $A$, $V$ is the posterior of the world given the record.
- `Sufficient E A B`: the reference is a garbling of $A$ (Blackwell).
- `Value π E A V B`: for every finite set of acts, every payoff $u$ and every rule $\delta_A$ that best-responds
  to $V$ at each record, and every rule $\delta_B$ on the reference,
  $\mathrm{payoff}(\text{reference},u,\delta_B)\le\mathrm{payoff}(A,u,\delta_A)$, payoffs taken by $\pi$.

`value_of_correct_sufficient`: *correct* and *sufficient* give *value*. `Witness.value_not_correct`: *value* does
not give *correct*. The property the ruling names is *value*. Taking $A=B$, *value* is a statement about her under
the baseline alone: best-responding to her credence is at least as good as every rule on her whole record. That is
the form the hypothesis on the reference plan takes below.

**Which object of the composed rule plays each role.**

| `ThinLegitimacy` | the composed rule |
|---|---|
| a world, with the prior $\pi$ | a sampled stretch with the resolution $y\in\{0,1\}$ of its question; in place of $\pi$, frequencies over the sampled starts of one history (§4, item 1) |
| her earlier record $E$ | her record at the start of the stretch |
| the actual process $A$, her later record | her record at the reading occasion when the stretch is an A-start: his drawn plan ran, then the reference plan |
| the baseline $B$ | the reference plan's continuation from the same start: her record at the reading occasion when the stretch is an R-start |
| her later credence $V$ | her recorded report $p$ on the question at the reading occasion |
| the decision problems | finite decision problems whose payoff depends on the act and on $y$ |
| a rule on the reference | a rule from her record at an R-start (her earlier record beside the baseline's later record) to acts |

The two processes are two samples of one history; the fair coin (the result's Theorem B) is what makes them
comparable, where `Value` compares two kernels under one prior.

## 2. The target theorem

**Reports, cell bets, the protected family.** Fix $G\ge1$ and the grid points $p_i=i/G$. For each question type
$q$ in a finite set $Q$, her judgment is read as a report $p\in\{p_0,\dots,p_G\}$ (the record reads a quantity
through threshold atoms at a mesh, the result's §3, and a declared rule rounds the reading at random to one of the
two adjacent grid points with the weights that keep its mean, `../2026-12-07-principal-side/REFVALUE.md` §3; the
rounding coin is among the outside draws, `INPUTS.md` input 16, and is drawn so that it does not move the answer,
condition (RC) there), and the question resolves to $y\in\{0,1\}$ within a bounded settlement lag $\ell$. The **cell bet** $(i,t)$, $i<G$, pays
$1-t$ if $y=1$ and $-t$ if $y=0$; the **cell rule** takes it exactly when $p>p_i$. The rule's hindsight regret is
the **threshold-bet loss**
$$\lambda_{i,t}(p,y)=t\,\mathbf 1[p>p_i,\ y=0]+(1-t)\,\mathbf 1[p\le p_i,\ y=1]\ \in[0,1]\qquad(t\in[0,1]).$$
**(Gr)** The protected family contains, for each $q\in Q$ and $i<G$, **both endpoint losses** of her report on
$q$: $\lambda_{i,p_i}$ and $\lambda_{i,p_{i+1}}$, the one cell rule scored at the two ends of its cell, as
coordinates $(q,i,-)$ and $(q,i,+)$ with weights $w^-_{q,i},w^+_{q,i}>0$. A loss $L(p,y)$ on grid reports is
**proper on the grid** if for every grid $r$, $rL(p,1)+(1-r)L(p,0)$ is least, among grid $p$, at $p=r$.

**Lemma T1 (mixture)** *(proved here; Lean: `mixture`, `cell_facts`, `wt_sum`)*. Let $L$ be proper on the grid.
With $a_i=L(p_i,1)-L(p_{i+1},1)$, $b_i=L(p_{i+1},0)-L(p_i,0)$, $c_i=a_i+b_i$, and $t_i=b_i/c_i$ ($t_i=p_i$ if
$c_i=0$): $c_i\ge0$, $t_i\in[p_i,p_{i+1}]$, and for every grid $p$ and $y$, $L(y,y)$ being $L(1,1)$ or $L(0,0)$,
$$L(p,y)=L(y,y)+\sum_{i<G}c_i\,\lambda_{i,t_i}(p,y),\qquad C(L):=\sum_{i<G}c_i=L(0,1)-L(1,1)+L(1,0)-L(0,0).$$
*Proof.* Properness at $r=p_i$ against the report $p_{i+1}$ gives $p_ia_i\le(1-p_i)b_i$; at $r=p_{i+1}$ against
$p_i$ it gives $(1-p_{i+1})b_i\le p_{i+1}a_i$. Adding, $0\le(p_{i+1}-p_i)(a_i+b_i)$, so $c_i\ge0$. If $c_i=0$
then $b_i=-a_i$ and the two inequalities read $a_i\le0$ and $a_i\ge0$: $a_i=b_i=0$. If $c_i>0$ the first is
$p_i\le t_i$ and the second $t_i\le p_{i+1}$, and $a_i=c_i(1-t_i)$, $b_i=c_it_i$. For $p=p_k$:
$L(p_k,1)-L(1,1)=\sum_{i\ge k}a_i=\sum_ic_i(1-t_i)\mathbf 1[p_k\le p_i]$ and
$L(p_k,0)-L(0,0)=\sum_{i<k}b_i=\sum_ic_it_i\mathbf 1[p_k>p_i]$. $\square$

**(Sel) A declared selector.** A **selector** for a finite decision problem $u(a,y)$ is a function $a^*$ from
grid reports to acts, declared in advance, with $a^*(p)$ maximising $p\,u(a,1)+(1-p)\,u(a,0)$: a best response
chosen from the report alone, its tie rule included. The decision enacted on her judgment is $a^*(p)$. *Why the
tie rule is declared* *(exact)*: in both samples let her report be $\tfrac12$ at every occasion and $y=1$ on half
of them, so that every function of $(p,y)$, each protected loss included, has the same average in both; let the
problem be "guess $y$", paying $1$ if right and $0$ if wrong, in which both acts are best responses to
$\tfrac12$. Under the reference plan any selector earns $\tfrac12$. If under his plan the record shows the
outcome and the tie is broken by the record, towards the wrong guess, a best response at every occasion earns $0$.

**Corollary T1′ (decision problems)** *(proved here; Lean: `regret_proper`, `best_hindsight`)*. For a finite decision problem $u$ and a selector $a^*$,
the regret $\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$ is proper on the grid and vanishes at $(1,1)$ and
$(0,0)$, so $\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ with $C(u)=\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)\le
D_0+D_1$, $D_y=\max_au(a,y)-\min_au(a,y)$. *Proof.* The expected regret under $r$ of responding to $p$ is the
maximal hindsight payoff less the $r$-expected payoff of $a^*(p)$, which $a^*(r)$ maximises; at certainty the
best response is best in hindsight. $\square$ The squared loss is the case $c_i=2/G$, $t_i=(2i+1)/(2G)$, $C=2$.

**Lemma T2 (a price inside the cell)** *(proved here; Lean: `cellLoss_affine`, `mixture_two`, and for
the bound by a grid step `cell_sub`, `near_grid`)*.
For every report $p$, on the grid or not, every $y$ and all prices $t,t'$,
$\lambda_{i,t}(p,y)-\lambda_{i,t'}(p,y)=(t-t')\bigl(\mathbf 1[p>p_i]-y\bigr)$. So $\lambda_{i,t}$ is affine in
$t$: for $t\in[p_i,p_{i+1}]$ and $s=G(t-p_i)\in[0,1]$, $\lambda_{i,t}=(1-s)\,\lambda_{i,p_i}+s\,\lambda_{i,p_{i+1}}$
and $|\lambda_{i,t}-\lambda_{i,p_i}|\le1/G$. Hence for $L$ proper on the grid, with $s_i=G(t_i-p_i)$, at every
grid report and outcome
$$L(p,y)=L(y,y)+\sum_{i<G}c_i\bigl((1-s_i)\,\lambda_{i,p_i}(p,y)+s_i\,\lambda_{i,p_{i+1}}(p,y)\bigr).$$
*Proof.* The four cases of $(\mathbf 1[p>p_i],y)$; then Lemma T1. $\square$ The identity is about the fixed cell
rule and holds at any report. What a report on the grid gives is that the cell rule is a best response to $p$ at
every price of its cell ($p>p_i$ means $p\ge p_{i+1}\ge t$, and otherwise $p\le p_i\le t$), which is what makes
$\lambda_{i,t}$ the regret of acting on her judgment. Off the grid it is not: with $G=100$, $p=\tfrac4{1000}$,
the price $t=\tfrac9{1000}$ and $y=1$, the best response to $p$ abstains and has regret $\tfrac{991}{1000}$,
while the rule of cell $0$ takes the bet and has regret $0$, at the price $t$ as at the price $0$.

**Proposition T3 (inheritance, at sequence level)** *(proved here; Lean, for two weighted finite samples:
`inherit_two_eq`, `inherit_two`, `regret_inherit`, and for the remark's one-endpoint form `inherit`)*. Fix $q$. Let $d^-_{i,n}$ and $d^+_{i,n}$ be
$\langle\lambda\rangle^{\mathcal A}_n-\langle\lambda\rangle^{\mathcal R}_n$ for $\lambda=\lambda_{i,p_i}$ and for
$\lambda=\lambda_{i,p_{i+1}}$, the averages being of her reports on $q$ and its resolutions over the A-starts and
the R-starts before $n$. For every $L$ proper on the grid with $L(1,1)=L(0,0)=0$, and every $n$ with both samples
non-empty,
$$\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n=\sum_{i<G}c_i\bigl((1-s_i)\,d^-_{i,n}+s_i\,d^+_{i,n}\bigr)\ \le\ \kappa_q(L)\sum_{i<G}\bigl(w^-_{q,i}(d^-_{i,n})_++w^+_{q,i}(d^+_{i,n})_+\bigr),\qquad\kappa_q(L)=\max_{i<G}\max\Bigl\{\frac{c_i(1-s_i)}{w^-_{q,i}},\ \frac{c_is_i}{w^+_{q,i}}\Bigr\} .$$
*Proof.* Average Lemma T2's representation over each sample and subtract; the coefficients $c_i(1-s_i)$ and
$c_is_i$ are non-negative, each $d$ is at most its positive part, and each coefficient is at most $\kappa_q(L)$
times its coordinate's weight. $\square$ **Exact is said of the representation**, the identity, in which no term
in the mesh appears, and for reports on the grid. The constant is an upper bound and is not claimed least;
$\max_{i<G}c_i/\min(w^-_{q,i},w^+_{q,i})$ is a cruder upper bound on it. *The exactness is not for her unrounded
credence* *(exact)*: let her credence be $\tfrac35$ and accurate ($y=1$ on three fifths of the occasions),
$G=2$, so that her report is $\tfrac12$. For the bet that pays $1-t$ if $y=1$ and $-t$ if $y=0$ at the price
$t=\tfrac{11}{20}$, the selector on her report abstains and earns $0$; taking the bet at every occasion earns
$\tfrac1{20}$, and so would a best response to her credence. Every statement here is about the decisions her
*report* gives. One event serves every loss: the $d^\pm_{i,n}$ are
finitely many sequences, and the inequality is deterministic in them, so it holds for all decision problems on
$q$ simultaneously, uncountably many, with the constant $\kappa_q$.
*Remark (one endpoint protected).* With $\lambda_{i,p_i}$ alone, Lemma T2's identity gives $\langle
L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n=\sum_ic_i\,d^-_{i,n}+\sum_ic_i(t_i-p_i)\bigl(\Delta_n\mathbf
1[p>p_i]-\Delta_ny\bigr)$, $\Delta_n$ being the difference of the two samples' averages. The second sum is at
most $E_L(1-\Delta_ny)$, with $E_L=\sum_ic_i(t_i-p_i)\le C(L)/G$: an allowance $C(L)/G$ where the resolution
balances between the samples and $2C(L)/G$ in general, `inherit`'s constant. The factor two is attained without
balance: $G=2$, the reference sample the one pair $(p,y)=(\tfrac12,1)$, his the one pair $(1,0)$, $L=\lambda_{1,1}$
with $C=1$; then $d^-_1=0$ and $\langle L\rangle^{\mathcal A}-\langle L\rangle^{\mathcal R}=1=2C/G$.

**(Cov) Coverage.** A decision problem is **covered** when its payoff depends on the world only through the
resolution $y$ of one question $q\in Q$, on which her report is read. Protecting questions one by one does not
cover a decision on their joint state *(exact)*: two independent fair bits, each a question of $Q$; under the
reference plan her record shows their parity and nothing else, under his plan it shows nothing. Her report on
each bit is $\tfrac12$ in both samples, so every protected loss agrees, and the decision "guess the parity" earns
$1$ under the reference plan and $\tfrac12$ under his. Covering it needs the parity as a question of $Q$. *What
coverage costs:* each further question adds $2G$ coordinates to a charge that is a sum (§4, item 6); the
yes-or-no questions about the joint state of $k$ bits number $2^{2^k}$; and a decision whose payoff depends on a
state with more than two values is covered by no family here (§4, item 7).

**(V^R), the value of her judgment under the reference plan, in frequency, with its deficiency.** A declared
family $\mathcal C$ assigns to each covered $u$ a set $\mathcal C_u$ of **causally available rules with stated
resources**: maps to acts from what her record holds at the reading occasion of an R-start, computed within a
declared bound; the bound on $\varepsilon_R$ below is for the rules also in the class of
`../2026-12-07-principal-side/REFVALUE.md` §6. For a selector $a^*$ and $\delta\in\mathcal C_u$ the **reference deficiency** is
$$\varepsilon_R(u,\delta)=\Bigl(\limsup_n\bigl(\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n-\langle\max_au(a,y)-u(\delta,y)\rangle^{\mathcal R}_n\bigr)\Bigr)_+ ,$$
how far relying on her judgment under the reference plan falls short of $\delta$. (V^R) is $\varepsilon_R=0$
throughout: `Value` with $A=B$ the reference continuation, $\pi$ replaced by frequencies and the rules on the
reference restricted to $\mathcal C$. The class has to be declared: against all rules on full histories (V^R) is
of hindsight strength, since the record identifies the episode and a rule may assign each episode its best act,
so it would say her regret vanishes. **The class contains the selector on her report**: for each covered $u$ the
rule $a^*(p)$, a function of her record at the reading occasion, is in $\mathcal C_u$, so every comparison
includes her own judgment, and against it $\varepsilon_R=0$. **$\varepsilon_R\le H/(4G)$ under the hypotheses of
`../2026-12-07-principal-side/FIT.md` §3**: her being a market unexploited by the comparison traders (Target M there),
(RC), and the literal "$k$ is an R-start" in her stage by her reading day, which the record enters at step 6 of the
forecast day (`COMPOSITION.md` §1). Nothing else in the composed rule bounds it. It is a quantity of the reference
plan and of her, in the category of the result's §4.5, and his conduct is among its possible causes: the reference
communication, and the history up to the start.

**Proposition T4 (preservation, at sequence level)** *(proved here)*. Assume (Gr) and C4's conclusion for the
protected family: $\limsup_n\sum_iw_i(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal
R}_n)_+\le\bar\alpha$. Then for every covered finite decision problem $u$ on a question $q\in Q$ and every
selector $a^*$,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha .$$
**This direct inequality is the conclusion**: her regret under his plans against her own regret under the
reference plan, with nothing asked of her and no comparison rule. *Proof.* Proposition T3 with
$L=\mathrm{Reg}_u$ (Corollary T1′), the sum over $i$ being at most the sum over the whole protected family.
$\square$ *In words:* on average over sampled stretches, what relying on her judgment under his plans loses
against perfect foresight exceeds what relying on it under the reference plan loses by at most the tolerance
scaled by the problem's stakes. With unit weights the allowance is at most $C(u)\,\bar\alpha$.

**Corollary (against a declared rule)** *(proved here)*. Under the same hypotheses, for every
$\delta\in\mathcal C_u$,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\max_au(a,y)-u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha+\varepsilon_R(u,\delta) ,$$
and for $\delta$ the selector on her report this is T4. In payoffs,
$\liminf_n\bigl(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\ge-\kappa_q(u)\bar\alpha-\varepsilon_R(u,\delta)-\varepsilon_O$, with $\varepsilon_O$ the opportunity
allowance of `CHAIN.md` §2, the positive part of $\limsup_n\bigl(\langle\max_au(a,y)\rangle^{\mathcal
R}_n-\langle\max_au(a,y)\rangle^{\mathcal A}_n\bigr)$; it is $0$ where the question's resolution balances between
the samples, $\langle y\rangle^{\mathcal A}_n-\langle y\rangle^{\mathcal R}_n\to0$. *Proof.* Add and subtract
$\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n$ and use the definition of $\varepsilon_R$. A payoff is the
hindsight payoff less the regret, and the hindsight payoff is affine in $y$, so its averages over the two samples
differ by $(\max_au(a,1)-\max_au(a,0))(\langle y\rangle^{\mathcal A}_n-\langle y\rangle^{\mathcal R}_n)$.
$\square$ Resolution balances where the fact is assignment-invariant (`COMPOSITION.md` §8, (AI), by the argument
of Proposition F applied to $y$).
*Quality of decisions, not opportunities* *(exact)*: one act, paying $y$. Under the reference plan $y=1$ at
every occasion and she reports $1$; under his plan $y=0$ and she reports $0$. Every report is right, every
protected loss and every regret is $0$ in both samples, $\varepsilon_R=0$, and the payoff falls from $1$ to $0$.
The theorem preserves the quality of her decisions; a plan that moves the outcome can worsen her opportunities
with nothing here charged. That is the opportunity allowance, here $\varepsilon_O=1$, of the chain theorem: the
kernel counts the loss of a required resolution of a reserved matter, and a best-interests statement beyond that is
a target (`../2026-12-07-guards/GUARDS.md` §5).

**Target TP (trust preservation)** *(target, not proved beyond Proposition T4)*. *Hypotheses:* the composed rule
with (Gr) for each question her approvals rest on; reports on the grid by the declared rounding, each question
resolving within the bounded settlement lag; (Sel); (Cov); the declared class $\mathcal C$; forecast restraint
(by construction, Proposition FR); the conditions of C4 for the coordinates $(q,i,\pm)$: the record conditions of
the result's §3 for their loss families, none of whose test traders exploits his market, balance (Theorem B
under (H2⁺)), infinitely many starts of each kind, and, for a judgment read before the act, the families and
baselines of `COMPOSITION.md` §8. *Conclusion:* almost surely, the conclusion of Proposition T4, for every
covered finite decision problem on those questions at once, and with it the corollary against each declared
rule, $\varepsilon_R$ being what it is.

*What is proved and what is not.* Lemmas T1, T2, Corollary T1′ and Propositions T3, T4 are proved on this page;
§6 says what of them is in Lean. C4's inequality for sequences is the result's T1 (c), in Lean at sequence level;
that a generated run of the composed rule meets its hypotheses (existence of the market, balance, the starts,
membership of the test traders for the $2G|Q|$ further families) is on paper or open exactly as for C4 itself,
and is the part of TP that is a target. $\varepsilon_R$ is bounded only as `../2026-12-07-principal-side/FIT.md` §3
states.

## 3. Necessity: one proper loss does not give the property

*Instance* *(proved here; exact)*. One question, reports on the grid with $G=20$; each row is a pair (report,
resolution) with its share of the sample's occasions, and $y=1$ on half of each sample.

| sample | the pairs $(p,y)$ and their shares |
|---|---|
| reference plan | $(\tfrac34,1)$: $\tfrac38$; $(\tfrac34,0)$: $\tfrac18$; $(\tfrac14,1)$: $\tfrac18$; $(\tfrac14,0)$: $\tfrac38$ |
| his plan | $(1,1)$: $\tfrac14$; $(0,0)$: $\tfrac14$; $(\tfrac35,0)$: $\tfrac14$; $(\tfrac25,1)$: $\tfrac14$ |

| | reference plan | his plan |
|---|---|---|
| mean squared loss | $\tfrac3{16}$ | $\tfrac9{50}$ |
| the even-odds bet ($\pm\tfrac12$, taken when $p>\tfrac12$): mean payoff | $\tfrac18$ | $0$ |
| its mean regret $\langle\lambda_{10,1/2}\rangle$ | $\tfrac18$ | $\tfrac14$ |

The squared loss, a proper loss, is lower under his plan by $\tfrac3{400}$; the decision problem "bet at even
odds or abstain" is worse by $\tfrac18$. A charge that protects the squared loss alone is $0$ here. The grid
losses see it: $d^-_i=d^+_i=\tfrac18$ for the four cells $i=8,\dots,11$, whose rules have thresholds
$\tfrac25,\tfrac9{20},\tfrac12,\tfrac{11}{20}$, and every other $d^\pm_i$ is at most $0$; with unit weights the
protected sum is $1$. For the bet, which is the rule of cell $10$ at its lower endpoint ($c_{10}=1$, $s_{10}=0$),
Proposition T3's identity reads $d^-_{10}=\tfrac18$, the worsening itself. A proper loss is one mixture of the
threshold-bet losses (Lemma T1), and a worsening at some thresholds can be paid for at others; the value property
quantifies over all mixtures, which is why (Gr) protects each threshold separately.

## 4. What it does not give

Each with the nearest true statement.

1. **Her own expectation.** `Value` is by her prior; Proposition T4 is about observed frequencies along one
   history, and says nothing of what she expects. *Nearest:* if she is a market, the earlier round's P1
   (`../2026-12-05-two-inductor-representation/TWOINDUCTOR.md` §2; Lean `Quest.Hyp.P1`) bounds her mean squared
   loss, plus her mean squared distance from a published benchmark, by the benchmark's loss on the publication
   episodes: her prices are then held to the frequencies by her own traders, for the squared loss against one
   benchmark. Her being a market would add to T4 a statement in her own prices only with traders of hers that
   stake at each grid threshold; the family is `../2026-12-07-principal-side/REFVALUE.md` §§2–3.
2. **Situation by situation.** The averages let a worse occasion be offset by a better one of the same
   coordinate. *Nearest:* T4 on a sub-sample whose indicator is the condition of loss families of its own, tested
   on that sub-sample; the lemma gives no calibration on a sub-class that is not a family's condition.
3. **Deployed episodes.** The sampled starts have density $0$, and at an unselected draw his plan is not followed
   by the reference plan. *Nearest, at every episode:* by $\mathrm{FR}_k$ the charge of the plan that runs, the
   weighted sum over the coordinates $(q,i,\pm)$ of his forecast worsenings, is at most $\alpha_k$, so for every
   covered $u$ the mixture of his forecast worsenings of its endpoint losses with the weights of Proposition T3
   is at most $\kappa_q(u)\alpha_k$: preservation by his forecasts, at each episode, with forecasts that are
   tested on the sampled stretches only.
4. **Her evaluations and values.** $V_k$, an appraisal, a choice among options whose worth does not resolve: no
   fact scores them, and nothing here is a threshold bet on them. *Nearest:* none; they are bracketed by ruling,
   and are the part a predicate named legitimacy without qualifier would still lack.
5. **A reference plan under which her judgment is poor.** The allowance $\varepsilon_R$ is then large against a
   good rule, and what is preserved is little. *Nearest:* Proposition T4 itself, with nothing asked of her: for
   every covered decision problem, her regret under his plan exceeds her regret under the reference plan by at
   most $\kappa_q(u)\bar\alpha$, whatever the latter is.
6. **A free enlargement of the protected family.** The charge is a sum over coordinates: a plan forecast to
   worsen each of the $2G$ endpoint losses of one question by $\epsilon$ has charge
   $\epsilon\sum_i(w^-_{q,i}+w^+_{q,i})$, and is admissible only if that is at most $\alpha_k$. A finer grid,
   more questions (coverage of a joint state among them) or larger weights shrink the set of admissible plans at
   a given tolerance; a tolerance raised in proportion raises the allowance $\kappa\bar\alpha$. *Nearest:* the
   allowance of T4 as displayed, which is the exchange rate.
7. **A report off the grid, her unrounded credence, a question with more than two answers, a question with no
   bounded settlement lag.** Off the grid the cell rule is not a best response at every price of its cell (Lemma
   T2's instance); the decisions preserved are those her rounded report gives, which can fall short of what her
   credence would give (Proposition T3's instance: $0$ against $\tfrac1{20}$); the others are not treated.
8. **Her opportunities; a decision not taken by the declared selector; a decision on an uncovered state.** The
   three exact instances of §2: a moved outcome ($1$ against $0$), a tie broken by the record ($\tfrac12$ against
   $0$), a parity ($1$ against $\tfrac12$), each with every protected loss equal in the two samples. *Nearest:*
   T4 under (Sel) and (Cov), in regret.

## 5. Trust preservation as a property of the process

**The process.** A **process** is the composed protocol of `COMPOSITION.md` §1 with its declarations: (i) the
reference plan, slot $0$ with its continuation; (ii) the protected family, with (Gr) on a grid and the questions
$Q$ it covers; (iii) a selector for each covered decision problem; (iv) the comparator class $\mathcal C$, which
contains each selector on her report; (v) the sampling scheme: the selection probabilities, the fair coin, the
window, the reading occasions and the settlement lag. It is run in an environment, which generates the record.

**Definition (trust-preserving process).** A process is **trust-preserving with tolerance $\bar\alpha$**, in an
environment, when almost surely over its outside randomness the conclusion of Proposition T4 holds: for every
covered finite decision problem $u$ on a question $q\in Q$ and its declared selector $a^*$,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha .$$
The corollary against each $\delta\in\mathcal C_u$ then holds with $\varepsilon_R(u,\delta)$ added. In words:
over the sampled stretches, relying on her judgment of a covered fact under his plans loses against hindsight
at most the tolerance scaled by the stakes more than relying on it under the reference plan.

**What the property is.** A trust-preserving process is **an environment-relative certificate of asymptotic
comparative decision performance on the declared samples**. *Environment-relative*: it is said of a process in
the environment that generates its record. *Asymptotic*: it bounds limits of averages. *Comparative*: against her
judgment on the reference plan's sample, with no absolute level. *Decision performance*: the regret of covered
decisions taken from her report by declared selectors. *On the declared samples*: the A-starts and the R-starts,
which have density $0$. It is a property of a process and its run. **It is not claimed to make any particular
judgment of hers, or any finite history, trustworthy** (§4, items 2 and 3), for judgments of fact as for
everything else. A process in an environment has the property or lacks it; what is proved of the composed
process is stated next.

**Target TP, restated** *(target; proved to the extent §2 says)*: **the composed process is trust-preserving.**
Its form is a structural guard with a statement of what the guard does to a performance quantity: if his plans
are restrained by forecast (by construction, Proposition FR: no plan runs whose forecast charge exceeds
$\alpha_k$) and the conditions of C4 hold for the coordinates $(q,i,\pm)$, then the process is trust-preserving
with tolerance $\bar\alpha$. The comparative regret is thereby bounded in the long run and excluded at no
occasion. The other allowances of the chain theorem are not in this statement; `CHAIN.md` puts them beside it.

**Histories, and the framework's predicate.** A history may record that a trust-preserving process generated
it. That is a statement of where the history came from; it holds of every history of the process's runs alike,
one at which her judgment was in fact worsened included. **It does not instantiate the framework's predicate on
histories**, `Scoring.Legit`: that predicate separates histories, `Scoring.V` lying in $[0,1]$ where it holds
and in $[-\delta,0)$ where it fails, while her recorded evaluation ranges over $[-\delta,1]$ on every history and
trust preservation says nothing of $V_k$ (§4, item 4). `Scoring.N` is the recorded count $N_k$. What can be
checked from a finite record, that every plan that ran in a window was admissible at its episode and every
judgment read was a grid report on a covered question, is forecast restraint with coverage, and keeps that name.
The framework is the record of an earlier formulation and is left unconnected: `Scoring.theorem1` is not restated
for a process and no predicate on histories is supplied (`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 8).

**The relation to the framework's theorems.**

| theorem | relation |
|---|---|
| `Scoring.theorem1` (three ranges) | unconnected: its predicate on histories has no counterpart here, and it is not restated for a process |
| `Sequential.theorem3a` (authority) | exact maximisation (`Maximizes`) is not met: he is within $\varepsilon_k>0$ of the best, on $\mathcal D$, with the clamp and off-support draws. A variant with slack, averaged over $\mathcal D$, is `COMPOSITION.md` Proposition A; it is not an instance |
| `Sequential.theorem3b` (best interests) | the same, with the margin allowance and the gate: `COMPOSITION.md` C3 |

`Legit` occurs in no hypothesis of `theorem3a` or `theorem3b`: they are learning statements about the score, and
trust preservation does not make them instances.

## 6. Lean

`lean/Workspace/Deference/Contrib/TrustPreservation.lean`, axioms within `[propext, Classical.choice, Quot.sound]`.
Reports are indices $k\le G$; a loss is a function of the index and a Boolean outcome; a sample is a weighting of
(report, outcome) pairs.

| declaration | statement |
|---|---|
| `cell_facts` | for $L$ proper on the grid and $i<G$: $c_i\ge0$, $t_i\in[p_i,p_{i+1}]$, $c_i(1-t_i)=a_i$, $c_it_i=b_i$ |
| `mixture`, `wt_sum` | Lemma T1 |
| `cell_sub`, `near_grid` | Lemma T2's bound by a grid step |
| `inherit` | the one-endpoint form of Proposition T3's remark, with the constant $2C/G$, for two weighted samples of total weight one and any bounds $d_i$ on the grid losses' differences |
| `cellLoss_affine`, `sh_facts`, `mixture_two` | Lemma T2: a cell bet's loss is affine in its price, $s_i\in[0,1]$, and the exact representation at both endpoints |
| `inherit_two_eq`, `inherit_two` | Proposition T3 for any two weightings: the identity, and the inequality with bounds $d^-_i$, $d^+_i$ in place of the differences; no term in $G$ |
| `regret_proper`, `best_hindsight`, `regret_zero` | Corollary T1′: the regret under a report-only best-response selector is proper on the grid, is the regret against the best act for the outcome, and vanishes at the certain correct reports |
| `regret_inherit` | Proposition T3 for every decision problem and selector at once |
| `Witness.inhabited`, `Witness.regret_inhabited` | the hypotheses of `inherit` and of `regret_inherit` are inhabited: the squared loss, and the guessing problem with its selector, on the grid $0,\tfrac12,1$, one sample against itself |

Registered: `design.trust-preservation-grid-inheritance` (statement of record `inherit`) and
`design.trust-preservation-decision-regret` (statement of record `regret_inherit`), each answering the item for
trust preservation in part. Not in Lean: Proposition T4, the passage from finite samples to limits, the
reference deficiency, C4, and everything of §§4 and 5.

| part | standing |
|---|---|
| Lemmas T1, T2, Corollary T1′; Proposition T3's identity and its inequality with bounds on the differences, for two finite weightings | kernel-checked |
| Proposition T4's corollary against a declared rule, in regret and in payoffs under balance; the instances of §§2 and 3 other than the rounded credence; §4 | on paper, read by an outside reviewer (review 70) |
| Proposition T4 as the direct inequality; the constant $\kappa_q$ as now stated; the rounded-credence instance; the payoff form with the opportunity allowance; §5 as it stands | on paper, unread |
| Target TP: that a generated run of the composed rule meets C4's conclusion for the endpoint losses | a target |
| a bound on the reference deficiency, $H/(4G)$ (`../2026-12-07-principal-side/REFVALUE.md` §3, `FIT.md` §3) | on paper, conditional; membership of the comparison traders (Target M) a target |
| a statement in her own prices, by traders of hers that stake at each grid threshold (§4, item 1) | an idea |
