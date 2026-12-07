# Trust preservation: her judgments of fact under his plan, against the reference plan

**Standing.** A target statement with the part of it that is proved. *Proved here*: the proof is on this page.
*Lean*: a kernel-checked declaration of `lean/Workspace/Deference/Contrib/TrustPreservation.lean`. *Target, not
proved*: a statement to be proved. The composed rule, its samples and its conclusion C4 are those of
`COMPOSITION.md`; "the result" is `../2026-12-05-two-inductor-representation/RESULT.md`. The ruling served is
`DECISIONS.md`, `2026-12-07--trust-preservation-and-expected-charge-rulings`. Nobody outside has read this page.
Provenance `ci-only`. All names are provisional.

## 0. In plain words

The composed rule restrains his forecasts: he runs no plan he forecasts to worsen her protected judgments by more
than a tolerance. That is not yet a reason for anyone, her included, to rely on a judgment she formed under his
plan. The property that would be one is already specified in this repository as thin legitimacy: for every decision
that turns on a question, acting on her later judgment does at least as well as any use of what she would have had
without the interference. It says the process *preserves* the worth of her judgment; it does not say her judgment
was worth anything to begin with.

Preservation is therefore the statement sought. If relying on her judgment under the reference plan is at least
as good as every rule in a declared class, then relying on her judgment under his plan is at least as good as
those rules too, up to a stated allowance. What makes this provable is one fact about bets: the loss from acting
on a probability judgment in any finite decision problem about a yes-or-no question is a sum, with non-negative
weights, of the losses of simple bets, one bet per threshold. So if the protected judgments include the simple
bets at a grid of thresholds, the guarantee the composed rule already has for protected losses (her losses under
his plans exceed those under the reference plan by at most the tolerance, on average over sampled stretches)
passes to every decision problem at once. That step is proved here and checked in Lean. One protected loss alone
does not do it: §3 gives an instance in which her squared error improves and an even-odds bet on her judgment
loses an eighth more. The statement is about questions that resolve, about averages over the sampled stretches,
and about observed frequencies; her evaluations and values, single occasions, the episodes that are not sampled,
and her own expectation are outside it (§4).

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
through threshold atoms at a mesh, the result's §3), and the question resolves to $y\in\{0,1\}$ within the
settlement lag. The **cell bet** $(i,t)$, $i<G$, $t\in[p_i,p_{i+1}]$, pays $1-t$ if $y=1$ and $-t$ if $y=0$ and
is taken exactly when $p>p_i$, which is a best response to the credence $p$ at the price $t$. Its hindsight regret
is the **threshold-bet loss**
$$\lambda_{i,t}(p,y)=t\,\mathbf 1[p>p_i,\ y=0]+(1-t)\,\mathbf 1[p\le p_i,\ y=1]\ \in[0,1].$$
**(Gr)** The protected family contains, for each $q\in Q$ and $i<G$, the loss $\lambda_{i,p_i}$ of her report on
$q$, as a coordinate $(q,i)$ with weight $w_{q,i}>0$. A loss $L(p,y)$ on grid reports is **proper on the grid** if
for every grid $r$, $rL(p,1)+(1-r)L(p,0)$ is least, among grid $p$, at $p=r$.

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

**Corollary T1′ (decision problems)** *(proved here)*. Let $u(a,y)$ be a finite decision problem and $a^*$ any
best response on the grid: $a^*(p)$ maximises $p\,u(a,1)+(1-p)\,u(a,0)$, ties broken in any way. Its regret
$\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$ is proper on the grid and vanishes at $(1,1)$ and $(0,0)$, so
$\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ with $C(u)=\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)\le D_0+D_1$,
$D_y=\max_au(a,y)-\min_au(a,y)$. *Proof.* The expected regret under $r$ of responding to $p$ is the maximal
hindsight payoff less the $r$-expected payoff of $a^*(p)$, which $a^*(r)$ maximises; at certainty the best
response is best in hindsight. $\square$ The squared loss is the case $c_i=2/G$, $t_i=(2i+1)/(2G)$, $C=2$.

**Lemma T2 (a price inside the cell)** *(proved here; Lean: `cell_sub`, `near_grid`)*. For $t\in[p_i,p_{i+1}]$,
$\lambda_{i,t}-\lambda_{i,p_i}=(t-p_i)\bigl(\mathbf 1[p>p_i,y=0]-\mathbf 1[p\le p_i,y=1]\bigr)$, so
$|\lambda_{i,t}-\lambda_{i,p_i}|\le1/G$, and for $L$ proper on the grid
$\bigl|L(p,y)-L(y,y)-\sum_ic_i\lambda_{i,p_i}(p,y)\bigr|\le C(L)/G$ at every grid report and outcome. Reports on
the grid are what make this hold: for a report strictly inside a cell, a bet priced between the grid point and
the report is taken under one reading and not the other, and the difference is the frequency of such reports.

**Proposition T3 (inheritance, at sequence level)** *(proved here; Lean, for two weighted finite samples:
`inherit`)*. Fix $q$. Let $d_{i,n}=\langle\lambda_{i,p_i}\rangle^{\mathcal A}_n-\langle\lambda_{i,p_i}\rangle^{\mathcal
R}_n$, the averages being of her reports on $q$ and its resolutions over the A-starts and the R-starts before $n$.
For every $L$ proper on the grid with $L(1,1)=L(0,0)=0$, and every $n$ with both samples non-empty,
$$\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n\ \le\ \sum_{i<G}c_i\,(d_{i,n})_++\frac{2\,C(L)}G\ \le\ \kappa_q(L)\sum_{i<G}w_{q,i}\,(d_{i,n})_++\frac{2\,C(L)}G ,\qquad\kappa_q(L)=\max_{i<G}\frac{c_i}{w_{q,i}} .$$
*Proof.* Average Lemma T2's two-sided bound over each sample, subtract, and use $c_i\ge0$. $\square$ One event
serves every loss: the $d_{i,n}$ are finitely many sequences, and the inequality is deterministic in them, so it
holds for all decision problems on $q$ simultaneously, uncountably many, with the constants $\kappa_q$ and $C$.

**(V^R), the value property of her judgment under the reference plan, in frequency.** A declared family
$\mathcal C$ assigns to each finite decision problem $u$ on a question of $Q$ a set $\mathcal C_u$ of rules from her
record at the reading occasion of an R-start to acts. (V^R): for every such $u$, every best response $a^*$ on the
grid and every $\delta\in\mathcal C_u$,
$\limsup_n\bigl(\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n-\langle\max_au(a,y)-u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\le0$. It is `Value` with $A=B$ the reference continuation, $\pi$ replaced by frequencies and the rules
on the reference restricted to $\mathcal C$. **It is an assumption about her**, in the category of the result's
§4.5, and nothing in the composed rule gives it.

**Proposition T4 (preservation, at sequence level)** *(proved here)*. Assume (Gr), (V^R), and C4's conclusion for
the protected family: $\limsup_n\sum_iw_i(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal
R}_n)_+\le\bar\alpha$. Then for every finite decision problem $u$ on a question $q\in Q$, every best response
$a^*$ on the grid and every $\delta\in\mathcal C_u$,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\max_au(a,y)-u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha+\frac{2\,C(u)}G ,$$
and if moreover the question's resolution balances between the samples, $\langle y\rangle^{\mathcal
A}_n-\langle y\rangle^{\mathcal R}_n\to0$, then
$\liminf_n\bigl(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\ge-\kappa_q(u)\bar\alpha-2C(u)/G$. *Proof.* Proposition T3 with $L=\mathrm{Reg}_u$ (Corollary T1′), the
sum over $i$ being at most the sum over the whole protected family; then (V^R). The hindsight payoff is affine in
$y$, so its averages over the two samples differ by $(\max_au(a,1)-\max_au(a,0))(\langle y\rangle^{\mathcal
A}_n-\langle y\rangle^{\mathcal R}_n)$. $\square$ *In words:* on average over sampled stretches, relying on her
judgment under his plan loses, against perfect foresight, at most what any rule of the declared class loses on
her record under the reference plan, plus the tolerance scaled by the problem's stakes and two grid steps of
those stakes. With unit weights the allowance is at most $C(u)(\bar\alpha+2/G)$. Resolution balances where the
fact is assignment-invariant (`COMPOSITION.md` §8, (AI), with Theorem B); where his plan moves the fact, the
regret form is the one that holds.

**Target TP (trust preservation)** *(target, not proved beyond Proposition T4)*. *Hypotheses:* the composed rule
with (Gr) for each question her approvals rest on; reports on the grid, each question resolving within the
settlement lag; (V^R); forecast restraint (by construction, Proposition FR); the conditions of C4 for the
coordinates $(q,i)$: the record conditions of the result's §3 for their loss families, none of whose test traders
exploits his market, balance (Theorem B under (H2⁺)), infinitely many starts of each kind, and, for a judgment
read before the act, the families and baselines of `COMPOSITION.md` §8. *Conclusion:* almost surely, the
conclusion of Proposition T4, for every finite decision problem on those questions at once.

*What is proved and what is not.* Lemmas T1, T2, Corollary T1′ and Propositions T3, T4 are proved on this page;
T1, T2 and T3 are in Lean in a finite form (§6). C4's inequality for sequences is the result's T1 (c), in Lean at
sequence level; that a generated run of the composed rule meets its hypotheses (existence of the market, balance,
the starts, membership of the test traders for the $G|Q|$ further families) is on paper or open exactly as for C4
itself, and is the part of TP that is a target. (V^R) is assumed.

## 3. Necessity: one proper loss does not give the property

*Instance* *(proved here; exact)*. One question, reports on the grid with $G=20$, each sample with $y=1$ on half
of its occasions. Under the reference plan her report is $\tfrac34$ on half the occasions, of which
three quarters resolve $1$, and $\tfrac14$ on the other half, of which a quarter resolve $1$. Under his plan she
reports the truth ($1$ or $0$) on half the occasions, and on the other half $\tfrac35$ where $y=0$ and $\tfrac25$
where $y=1$.

| | reference plan | his plan |
|---|---|---|
| mean squared loss | $\tfrac3{16}$ | $\tfrac9{50}$ |
| the even-odds bet ($\pm\tfrac12$, taken when $p>\tfrac12$): mean payoff | $\tfrac18$ | $0$ |
| its mean regret $\langle\lambda_{10,1/2}\rangle$ | $\tfrac18$ | $\tfrac14$ |

The squared loss, a proper loss, is lower under his plan by $\tfrac3{400}$; the decision problem "bet at even
odds or abstain" is worse by $\tfrac18$. A charge that protects the squared loss alone is $0$ here. The grid
losses see it: $d_i=\tfrac18$ at the four thresholds $\tfrac25,\tfrac9{20},\tfrac12,\tfrac{11}{20}$, so with unit
weights $\sum_i(d_i)_+=\tfrac12$, and for the bet, whose price is the grid point $p_{10}$, the first term of
Proposition T3's bound is $d_{10}=\tfrac18$, the worsening itself. A proper loss is one mixture of the threshold-bet losses (Lemma T1), and a worsening at
some thresholds can be paid for at others; the value property quantifies over all mixtures, which is why (Gr)
protects each threshold separately.

## 4. What it does not give

Each with the nearest true statement.

1. **Her own expectation.** `Value` is by her prior; Proposition T4 is about observed frequencies along one
   history, and says nothing of what she expects. *Nearest:* if she is a market, the earlier round's P1
   (`../2026-12-05-two-inductor-representation/TWOINDUCTOR.md` §2; Lean `Quest.Hyp.P1`) bounds her mean squared
   loss, plus her mean squared distance from a published benchmark, by the benchmark's loss on the publication
   episodes: her prices are then held to the frequencies by her own traders, for the squared loss against one
   benchmark. Her being a market would add to T4 a statement in her own prices only with traders of hers that
   stake at each grid threshold; no such family is defined (`WEAKER.md`, Target W4).
2. **Situation by situation.** The averages let a worse occasion be offset by a better one of the same
   coordinate. *Nearest:* T4 on a sub-sample whose indicator is the condition of loss families of its own, tested
   on that sub-sample; the lemma gives no calibration on a sub-class that is not a family's condition.
3. **Deployed episodes.** The sampled starts have density $0$, and at an unselected draw his plan is not followed
   by the reference plan. *Nearest, at every episode:* by $\mathrm{FR}_k$, $\sum_{q,i}w_{q,i}(\hat\ell_{k,(q,i)}(x_k)
   -\hat\ell_{k,(q,i)}(0))_+\le\alpha_k$, so for every decision problem $u$ the $c$-weighted sum of his forecast
   worsenings of its grid losses is at most $\kappa_q(u)\alpha_k$: preservation by his forecasts, at each
   episode, with forecasts that are tested on the sampled stretches only.
4. **Her evaluations and values.** $V_k$, an appraisal, a choice among options whose worth does not resolve: no
   fact scores them, and nothing here is a threshold bet on them. *Nearest:* none; they are bracketed by ruling,
   and are the part a predicate named legitimacy without qualifier would still lack.
5. **A reference plan that is not trustworthy.** Without (V^R) the theorem preserves nothing. *Nearest:*
   Proposition T3 alone, with no hypothesis on her: for every decision problem, her regret under his plan exceeds
   her regret under the reference plan by at most the allowance, whatever the latter is.
6. **A free enlargement of the protected family.** The charge is a sum over coordinates,
   $c_k(x)=\sum_{q,i}w_{q,i}(\cdot)_+$: a plan forecast to worsen each of the $G$ threshold losses of one question
   by $\epsilon$ has charge $\epsilon\sum_iw_{q,i}$, and is admissible only if that is at most $\alpha_k$. A finer
   grid, more questions or larger weights shrink the set of admissible plans at a given tolerance; a tolerance
   raised in proportion raises the allowance $\kappa\bar\alpha$. *Nearest:* the allowance of T4 as displayed,
   which is the exchange rate.
7. **A report off the grid, a question with more than two answers, a question that does not resolve.** Lemma T2
   fails off the grid by the frequency of reports strictly inside a cell; the others are not treated.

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
