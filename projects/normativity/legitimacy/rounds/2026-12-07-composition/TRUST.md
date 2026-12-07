# Trust preservation: her judgments of fact under his plan, against the reference plan

**Standing.** A target statement with the part of it that is proved. *Proved here*: the proof is on this page.
*Lean*: a kernel-checked declaration of `lean/Workspace/Deference/Contrib/TrustPreservation.lean`. *Target, not
proved*: a statement to be proved. The composed rule, its samples and its conclusion C4 are those of
`COMPOSITION.md`; "the result" is `../2026-12-05-two-inductor-representation/RESULT.md`. The rulings served are
`DECISIONS.md`, `2026-12-07--trust-preservation-and-expected-charge-rulings` and
`2026-12-07--legitimacy-of-the-process-rulings`. Outside review 69 read the page's first version (`REVIEWS.md`);
nobody outside has read this one. Provenance `ci-only`. All names are provisional.

## 0. In plain words

The composed rule restrains his forecasts: he runs no plan he forecasts to worsen her protected judgments by more
than a tolerance. That is not yet a reason for anyone, her included, to rely on a judgment she formed under his
plan. The property that would be one is already specified in this repository as thin legitimacy: for every decision
that turns on a question, acting on her later judgment does at least as well as any use of her record under the
declared reference continuation. It says the process *preserves* the worth of her judgment; it does not say her
judgment was worth anything to begin with.

Preservation is therefore the statement sought. However far relying on her judgment under the reference plan falls
short of a rule in a declared class, relying on her judgment under his plan falls short of that rule by no more,
up to a stated allowance. What makes this provable is one fact about bets: the loss from acting on a probability
judgment in any finite decision problem about a yes-or-no question is a sum, with non-negative weights, of the
losses of simple bets, one bet per threshold, each priced inside one cell of a grid. A bet's loss is linear in its
price, so if the protected judgments include each simple bet at the two ends of its cell, the guarantee the
composed rule already has for protected losses (her losses under his plans exceed those under the reference plan
by at most the tolerance, on average over sampled stretches) passes to every decision problem at once, exactly.
That step is proved here. One protected loss alone does not do it: §3 gives an instance in which her squared error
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
through threshold atoms at a mesh, the result's §3, and a declared rule rounds the reading to the grid), and the
question resolves to $y\in\{0,1\}$ within a bounded settlement lag $\ell$. The **cell bet** $(i,t)$, $i<G$, pays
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

**Corollary T1′ (decision problems)** *(proved here)*. For a finite decision problem $u$ and a selector $a^*$,
the regret $\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$ is proper on the grid and vanishes at $(1,1)$ and
$(0,0)$, so $\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ with $C(u)=\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)\le
D_0+D_1$, $D_y=\max_au(a,y)-\min_au(a,y)$. *Proof.* The expected regret under $r$ of responding to $p$ is the
maximal hindsight payoff less the $r$-expected payoff of $a^*(p)$, which $a^*(r)$ maximises; at certainty the
best response is best in hindsight. $\square$ The squared loss is the case $c_i=2/G$, $t_i=(2i+1)/(2G)$, $C=2$.

**Lemma T2 (a price inside the cell)** *(proved here; Lean, the bound by a grid step: `cell_sub`, `near_grid`)*.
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

**Proposition T3 (inheritance, at sequence level)** *(proved here; Lean, the one-endpoint form of the remark,
for two weighted finite samples: `inherit`)*. Fix $q$. Let $d^-_{i,n}$ and $d^+_{i,n}$ be
$\langle\lambda\rangle^{\mathcal A}_n-\langle\lambda\rangle^{\mathcal R}_n$ for $\lambda=\lambda_{i,p_i}$ and for
$\lambda=\lambda_{i,p_{i+1}}$, the averages being of her reports on $q$ and its resolutions over the A-starts and
the R-starts before $n$. For every $L$ proper on the grid with $L(1,1)=L(0,0)=0$, and every $n$ with both samples
non-empty,
$$\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n=\sum_{i<G}c_i\bigl((1-s_i)\,d^-_{i,n}+s_i\,d^+_{i,n}\bigr)\ \le\ \kappa_q(L)\sum_{i<G}\bigl(w^-_{q,i}(d^-_{i,n})_++w^+_{q,i}(d^+_{i,n})_+\bigr),\qquad\kappa_q(L)=\max_{i<G}\frac{c_i}{\min(w^-_{q,i},w^+_{q,i})} .$$
*Proof.* Average Lemma T2's representation over each sample and subtract; $c_i\ge0$ and $s_i\in[0,1]$. $\square$
The representation is exact: no term in the mesh appears. One event serves every loss: the $d^\pm_{i,n}$ are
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
declared bound. For a selector $a^*$ and $\delta\in\mathcal C_u$ the **reference deficiency** is
$$\varepsilon_R(u,\delta)=\Bigl(\limsup_n\bigl(\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n-\langle\max_au(a,y)-u(\delta,y)\rangle^{\mathcal R}_n\bigr)\Bigr)_+ ,$$
how far relying on her judgment under the reference plan falls short of $\delta$. (V^R) is $\varepsilon_R=0$
throughout: `Value` with $A=B$ the reference continuation, $\pi$ replaced by frequencies and the rules on the
reference restricted to $\mathcal C$. The class has to be declared: against all rules on full histories (V^R) is
of hindsight strength, since the record identifies the episode and a rule may assign each episode its best act,
so it would say her regret vanishes. **$\varepsilon_R$ is a quantity about her**, in the category of the result's
§4.5; nothing in the composed rule bounds it.

**Proposition T4 (preservation, at sequence level)** *(proved here)*. Assume (Gr) and C4's conclusion for the
protected family: $\limsup_n\sum_iw_i(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal
R}_n)_+\le\bar\alpha$. Then for every covered finite decision problem $u$ on a question $q\in Q$, every selector
$a^*$ and every $\delta\in\mathcal C_u$,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\max_au(a,y)-u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha+\varepsilon_R(u,\delta) .$$
**This regret form is the conclusion.** If moreover the question's resolution balances between the samples,
$\langle y\rangle^{\mathcal A}_n-\langle y\rangle^{\mathcal R}_n\to0$, then in payoffs
$\liminf_n\bigl(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\ge-\kappa_q(u)\bar\alpha-\varepsilon_R(u,\delta)$. *Proof.* Proposition T3 with $L=\mathrm{Reg}_u$
(Corollary T1′), the sum over $i$ being at most the sum over the whole protected family; then the definition of
$\varepsilon_R$. The hindsight payoff is affine in $y$, so its averages over the two samples differ by
$(\max_au(a,1)-\max_au(a,0))(\langle y\rangle^{\mathcal A}_n-\langle y\rangle^{\mathcal R}_n)$. $\square$ *In
words:* on average over sampled stretches, what relying on her judgment under his plan loses against perfect
foresight exceeds what a rule of the declared class loses on her record under the reference plan by at most the
tolerance scaled by the problem's stakes, plus her deficiency against that rule under the reference plan. With
unit weights the first allowance is at most $C(u)\,\bar\alpha$. Resolution balances where the fact is
assignment-invariant (`COMPOSITION.md` §8, (AI), by the argument of Proposition F applied to $y$).
*Quality of decisions, not opportunities* *(exact)*: one act, paying $y$. Under the reference plan $y=1$ at
every occasion and she reports $1$; under his plan $y=0$ and she reports $0$. Every report is right, every
protected loss and every regret is $0$ in both samples, $\varepsilon_R=0$, and the payoff falls from $1$ to $0$.
The theorem preserves the quality of her decisions; a plan that moves the outcome can worsen her opportunities
with nothing here charged. That is a separate matter, named and not guarded (`DECISIONS.md`,
`2026-12-07--legitimacy-of-the-process-rulings`, rule 3).

**Target TP (trust preservation)** *(target, not proved beyond Proposition T4)*. *Hypotheses:* the composed rule
with (Gr) for each question her approvals rest on; reports on the grid by the declared rounding, each question
resolving within the bounded settlement lag; (Sel); (Cov); the declared class $\mathcal C$; forecast restraint
(by construction, Proposition FR); the conditions of C4 for the coordinates $(q,i,\pm)$: the record conditions of
the result's §3 for their loss families, none of whose test traders exploits his market, balance (Theorem B
under (H2⁺)), infinitely many starts of each kind, and, for a judgment read before the act, the families and
baselines of `COMPOSITION.md` §8. *Conclusion:* almost surely, the conclusion of Proposition T4, for every
covered finite decision problem on those questions at once, $\varepsilon_R$ being what it is.

*What is proved and what is not.* Lemmas T1, T2, Corollary T1′ and Propositions T3, T4 are proved on this page;
§6 says what of them is in Lean. C4's inequality for sequences is the result's T1 (c), in Lean at sequence level;
that a generated run of the composed rule meets its hypotheses (existence of the market, balance, the starts,
membership of the test traders for the $2G|Q|$ further families) is on paper or open exactly as for C4 itself,
and is the part of TP that is a target. $\varepsilon_R$ is not bounded by anything here.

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
   stake at each grid threshold; no such family is defined (`WEAKER.md` §4).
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
   good rule, and what is preserved is little. *Nearest:* Proposition T3 alone, with nothing asked of her: for
   every covered decision problem, her regret under his plan exceeds her regret under the reference plan by at
   most $\kappa_q(u)\bar\alpha$, whatever the latter is.
6. **A free enlargement of the protected family.** The charge is a sum over coordinates: a plan forecast to
   worsen each of the $2G$ endpoint losses of one question by $\epsilon$ has charge
   $\epsilon\sum_i(w^-_{q,i}+w^+_{q,i})$, and is admissible only if that is at most $\alpha_k$. A finer grid,
   more questions (coverage of a joint state among them) or larger weights shrink the set of admissible plans at
   a given tolerance; a tolerance raised in proportion raises the allowance $\kappa\bar\alpha$. *Nearest:* the
   allowance of T4 as displayed, which is the exchange rate.
7. **A report off the grid, a question with more than two answers, a question with no bounded settlement lag.**
   Off the grid the cell rule is not a best response at every price of its cell (Lemma T2's instance); the others
   are not treated.
8. **Her opportunities; a decision not taken by the declared selector; a decision on an uncovered state.** The
   three exact instances of §2: a moved outcome ($1$ against $0$), a tie broken by the record ($\tfrac12$ against
   $0$), a parity ($1$ against $\tfrac12$), each with every protected loss equal in the two samples. *Nearest:*
   T4 under (Sel) and (Cov), in regret.

## 5. The instantiation it would license

**The predicate.** Three candidates for a history-level form.

- (a) *Windowed restraint with coverage.* $\mathrm{Legit}_k$: every plan that ran in episodes $k-H,\dots,k$ was
  admissible at its episode (Proposition FR's windowed form), and every judgment read in episode $k$ on which an
  approval rests is a grid report on a question of $Q$ with (Gr). Checkable from the record at $k$. The trust
  property is then a theorem about the family of legitimate histories (Target TP), not a property of each.
- (b) *A property of the run:* every history of a run generated by a rule for which TP holds is legitimate.
- (c) *In fact, history by history:* the judgment read at $k$ is no worse than under the reference plan. Not
  available: §4, item 2.

**Adopted: (a)**, agent-decided and reversible (`DECISIONS.md`, `2026-12-07--one-adviser-first-followup-design`),
to take effect when TP is in hand; until then the predicate keeps the name forecast restraint. *Rejected:* (b),
which is constant on his own runs, is not a function of the history the framework's `Scoring.Legit : H → Prop`
takes, and says nothing of a history the rule did not generate. Under (a), with TP, the name carried would be
*legitimacy for judgments of fact, preserved from the reference plan*.

**The framework's objects under (a).** `Scoring.Legit` is $\mathrm{Legit}_k$; on the composed rule's own histories
it holds at every episode at which the coverage clause does. `Scoring.N` is the recorded count $N_k$.
`Scoring.V` must lie in $[0,1]$ where $\mathrm{Legit}_k$ holds and in $[-\delta,0)$ where it fails. Her recorded
evaluation ranges over $[-\delta,1]$, and TP says nothing of $V_k$ (§4, item 4): the range is a convention on
the declared evaluation rule, and it stays queued (`DECISIONS.md`,
`open--evaluation-range-on-legitimate-histories`).

**What remains before the framework's theorems.**

| theorem | what is still needed |
|---|---|
| `Scoring.theorem1` (three ranges) | the evaluation-range convention; then it applies as stated, episode by episode. The preserved property enters only through the name of the middle and upper ranges |
| `Sequential.theorem3a` (authority) | exact maximisation (`Maximizes`) is not met: he is within $\varepsilon_k>0$ of the best, on $\mathcal D$, with the clamp and off-support draws. A variant with slack, averaged over $\mathcal D$, is `COMPOSITION.md` Proposition A; it is not an instance |
| `Sequential.theorem3b` (best interests) | the same, with the margin allowance and the gate: `COMPOSITION.md` C3 |

`Legit` occurs in no hypothesis of `theorem3a` or `theorem3b`: they are learning statements about the score. So
the instantiation the preserved property licenses is the reading of `theorem1`'s ranges, with (a) as the
predicate; the composition of the learning theorems does not wait on it, and it does not make them instances.

## 6. Lean

`lean/Workspace/Deference/Contrib/TrustPreservation.lean`, axioms within `[propext, Classical.choice, Quot.sound]`.
Reports are indices $k\le G$; a loss is a function of the index and a Boolean outcome.

| declaration | statement |
|---|---|
| `cell_facts` | for $L$ proper on the grid and $i<G$: $c_i\ge0$, $t_i\in[p_i,p_{i+1}]$, $c_i(1-t_i)=a_i$, $c_it_i=b_i$ |
| `mixture`, `wt_sum` | Lemma T1 |
| `cell_sub`, `near_grid` | Lemma T2 |
| `inherit` | Proposition T3's first inequality for two weighted samples of total weight one on the grid, with any bounds $d_i$ on the grid losses' differences in place of $(d_{i,n})_+$ |
| `Witness.inhabited` | the hypotheses of `inherit` are inhabited: the squared loss on the grid $0,\tfrac12,1$, one sample against itself |

Registered as `design.trust-preservation-grid-inheritance` (statement of record `inherit`), answering the item
for trust preservation in part. Not in Lean: Corollary T1′ (that a regret is proper on the grid), Proposition T4,
the passage from finite samples to limits, C4, and everything of §§4 and 5.
