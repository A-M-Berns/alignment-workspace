# The chain: how decision quality can be lost between her judgment and what is done

**Standing.** A theorem at sequence level, proved on this page from Proposition T4 of `TRUST.md`, with its
deterministic steps in Lean (`lean/Workspace/Deference/Contrib/ChainPreservation.lean`). The composed rule, its
samples and conclusions C1 to C6 are those of `COMPOSITION.md`; the grid, the selector, coverage, $\kappa_q(u)$
and the reference deficiency $\varepsilon_R$ are those of `TRUST.md` §2. The rulings served are `DECISIONS.md`,
`2026-12-07--legitimacy-of-the-process-rulings`, `2026-12-07--process-level-and-slots-rulings` and
`2026-12-07--guards-rulings`. Outside review
70 read the page with four allowances and the balance hypothesis (`REVIEWS.md`); the standing of each part is the
table of §7. Exact numbers were recomputed in rational arithmetic by a script kept outside the repository.
Provenance `ci-only`. All names are provisional.

## 0. In plain words

Between a fact and what is done about it on her behalf there are three steps: her judgment of the fact, her say
(what she authorises), and the act that is implemented. The payoff of what is done can fall below what a declared
rule would have earned on her record under the reference plan in five ways, and the chain theorem gives each a
measured allowance and adds them: her judgment decides worse than it does under the reference plan; her say
departs from the act her judgment calls for more than it does under the reference plan; what is done pays less
than what she authorised; her judgment under the
reference plan already falls short of the rule; and the best outcome available to her is worse under his plans
than under the reference plan. With a covered decision and all five at zero, what is done under his plans is, on
average over the sampled stretches, at least as good as the rule less her own departures from it under the
reference plan; for the rule that acts on her report, at least as good as what she authorises under the reference
plan.

**The chain is an account of how decision quality can be lost. It does not classify wrongs.** Each allowance is a
performance quantity: a payoff difference, observed and averaged. A wrong (misleading her, attaching a cost or a
reward to her answer, acting without her say, worsening her opportunities) can produce one, and so can conduct
that wrongs nobody; a wrong can also leave every allowance at zero (§2, the table of four instances). A wrong is
excluded or bounded by a structural guard on conduct, and a separate statement then says what the guard does to
an allowance. The composed rule's guard for her judgment is forecast restraint. The guards for her say, for what
is implemented and for her opportunities, and what each does to its allowance, are
`../2026-12-07-guards/GUARDS.md`.

## 1. The objects at a sampled start

Fix a covered finite decision problem $u(a,y)$ on a question $q\in Q$ (`TRUST.md` (Cov)) with its declared
selector $a^*$ (`TRUST.md` (Sel)), and let $D=\max_y\bigl(\max_au(a,y)-\min_au(a,y)\bigr)$. At a sampled start
$k$, with $y_k$ the question's resolution:

| object | what it is |
|---|---|
| $p_k$ | her report on $q$, on the grid, at the reading occasion |
| $a^*(p_k)$ | the act the declared selector gives on her report |
| $c_k$ | the act she authorises: her say |
| $a_k$ | the act implemented |
| $m_k=\max_au(a,y_k)$ | the best payoff available at the outcome |
| $s_k=u(a^*(p_k),y_k)-u(c_k,y_k)$ | the **signed say gap**, in $[-D,D]$: what the selector's act pays less what her say pays |
| $e^C_k=\bigl[u(a^*(p_k),y_k)-u(c_k,y_k)\bigr]_+$ | the **authorisation shortfall**: her say pays less than the selector's act |
| $e^F_k=\bigl[u(c_k,y_k)-u(a_k,y_k)\bigr]_+$ | the **implementation shortfall**: what is done pays less than the authorised act |

Both shortfalls lie in $[0,D]$. They are **observed** quantities: each needs $p_k$, $c_k$ and $a_k$ in the
record and $y_k$ settled. $\langle\cdot\rangle^{\mathcal A}_n$ and $\langle\cdot\rangle^{\mathcal R}_n$ are the
averages over the A-starts and the R-starts before $n$.

## 2. The chain theorem

**Lemma Ch (one occasion)** *(proved here; Lean: `chain_pt`)*.
$u(a_k,y_k)\ \ge\ u(a^*(p_k),y_k)-e^C_k-e^F_k$. *Proof.* $u(a^*(p_k),y_k)-u(a_k,y_k)$ is the sum of
$u(a^*(p_k),y_k)-u(c_k,y_k)\le e^C_k$ and $u(c_k,y_k)-u(a_k,y_k)\le e^F_k$. $\square$

**The five allowances.**

| allowance | name | what it is |
|---|---|---|
| $\varepsilon_T$ | comparative decision regret | a bound on $\limsup_n\bigl(\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal R}_n\bigr)$; Proposition T4 gives $\kappa_q(u)\,\bar\alpha$ |
| $\varepsilon_S$ | say worsening against the reference plan | $\varepsilon_S:=\bigl(\limsup_n(\langle s\rangle^{\mathcal A}_n-\langle s\rangle^{\mathcal R}_n)\bigr)_+$: how much further her say departs from the selector's act under his plans than under the reference plan (`../2026-12-07-guards/GUARDS.md` §4) |
| $\varepsilon_F$ | implementation shortfall against the authorised act | a bound on $\limsup_n\langle e^F\rangle^{\mathcal A}_n$ |
| $\varepsilon_R(u,\delta)$ | reference deficiency | `TRUST.md` §2: how far her judgment under the reference plan falls short of $\delta$, in regret |
| $\varepsilon_O$ | opportunity allowance | $\varepsilon_O:=\Bigl(\limsup_n\bigl(\langle m\rangle^{\mathcal R}_n-\langle m\rangle^{\mathcal A}_n\bigr)\Bigr)_+$: the worsening of her best available outcome between the samples |

**Theorem (the chain)** *(proved here from Proposition T4, and in `../2026-12-07-guards/GUARDS.md` §4 for her say
against the reference plan; Lean, the step from the limits in the form with (C) below: `chain_opp_limit`,
`chain_opp`)*. *Hypotheses.*

- **(T)** Proposition T4's corollary against a declared rule, in regret: for the rule $\delta\in\mathcal C_u$,
  $\limsup_n\bigl(\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal A}_n-\langle m-u(\delta,y)\rangle^{\mathcal
  R}_n\bigr)\le\varepsilon_T+\varepsilon_R(u,\delta)$. It holds under T4's hypotheses, (Gr) and C4's conclusion
  for the protected family with tolerance $\bar\alpha$, with $\varepsilon_T=\kappa_q(u)\bar\alpha$. No balance of
  the resolution between the samples is asked.
- **(F)** $\limsup_n\langle e^F\rangle^{\mathcal A}_n\le\varepsilon_F$.

*Conclusion.*
$$\liminf_n\Bigl(\bigl\langle u(a_k,y_k)\bigr\rangle^{\mathcal A}_n-\bigl\langle u(\delta,y)-s\bigr\rangle^{\mathcal R}_n\Bigr)\ \ge\ -\varepsilon_T-\varepsilon_S-\varepsilon_F-\varepsilon_R(u,\delta)-\varepsilon_O .$$
For $\delta$ the selector on her report the comparison is what she authorises under the reference plan, and
$\varepsilon_R=0$. Her own reasons for departing from the selector, present in both samples, cancel.

**The form with (C).** With **(C)** $\limsup_n\langle e^C\rangle^{\mathcal A}_n\le\varepsilon_C$ in place of
$\varepsilon_S$, the comparison with $\langle u(\delta,y)\rangle^{\mathcal R}_n$ holds:
$$\liminf_n\Bigl(\bigl\langle u(a_k,y_k)\bigr\rangle^{\mathcal A}_n-\bigl\langle u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \ge\ -\varepsilon_T-\varepsilon_C-\varepsilon_F-\varepsilon_R(u,\delta)-\varepsilon_O.$$
Neither form implies the other: where she departs from the selector on a third of the occasions in both samples
for a reason her report does not carry, $\varepsilon_C=\tfrac13$ and $\varepsilon_S=0$ (`GUARDS.md` §4).

*Proof of the form with (C)* (for the first form, `GUARDS.md` §4 adds and subtracts $\langle s\rangle^{\mathcal R}_n$
in the same steps). Since $u(a^*(p),y)=m-\mathrm{Reg}_u(p,y)$ and $u(\delta,y)=m-(m-u(\delta,y))$,
$$\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n=-\bigl(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle m-u(\delta,y)\rangle^{\mathcal R}_n\bigr)-\bigl(\langle m\rangle^{\mathcal R}_n-\langle m\rangle^{\mathcal A}_n\bigr).$$
Average Lemma Ch over the A-starts before $n$: the quantity of the conclusion is at least this less $\langle
e^C\rangle^{\mathcal A}_n$ and $\langle e^F\rangle^{\mathcal A}_n$. A limit inferior of a sum is at least the sum
of the limits inferior, $\liminf(-x_n)=-\limsup x_n$, and each limit superior is at most its allowance. $\square$

*In words:* over the sampled stretches, the payoff of what is actually done under his plans is at least the
payoff a declared rule earns on her record under the reference plan, less her own departures from the selector
there, less five allowances. The implementation shortfall is averaged over the A-starts, the sample the conclusion
is about; her say enters on both samples. The theorem is for one $u$, one $\delta$; since T4 holds for all covered
problems at once, so does the chain wherever (F) and the bound on the say allowance do.

**Corollary (the balanced form)** *(proved here; Lean: `chain`)*. The best payoff is affine in the outcome:
$m_k=m^0+(m^1-m^0)y_k$ with $m^y=\max_au(a,y)$, so $\varepsilon_O\le|m^1-m^0|\,\limsup_n\bigl|\langle
y\rangle^{\mathcal R}_n-\langle y\rangle^{\mathcal A}_n\bigr|$. Where the resolution balances between the
samples, or $m^1=m^0$, $\varepsilon_O=0$ and the conclusion has four allowances. *Remark (in regret)* *(proved
here)*. By Lemma Ch the regret of what is done, $m_k-u(a_k,y_k)$, is at most $\mathrm{Reg}_u(p_k,y_k)+e^C_k+e^F_k$,
so $\limsup_n\bigl(\langle m-u(a_k,y_k)\rangle^{\mathcal A}_n-\langle m-u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\le\varepsilon_T+\varepsilon_C+\varepsilon_F+\varepsilon_R$: the opportunity allowance is the whole
difference between the regret statement and the payoff statement.

**What can produce each allowance, and its standing in the composed rule.**

| allowance | a wrong that can produce it | standing in the composed rule |
|---|---|---|
| $\varepsilon_T$ | making her judgment worse than under the reference plan: a lie, a true statement chosen to mislead | **bounded, under hypotheses.** Forecast restraint bounds his forecast charge of the plan that runs by the tolerance $\alpha_k$, at every episode, by construction (Proposition FR). That the worsening in fact is at most $\bar\alpha$ on the sampled stretches is C4, in the long run, under its calibration and balance premises; for a generated run it is a target. A plan of $M^0$ has charge $0$ by the definition of its forecasts, and is realised as no worsening only with those premises or, for the reference communication, assignment invariance (`COMPOSITION.md` §8) |
| $\varepsilon_S$ | coercion or bribery: a cost or a reward tied to her answer; pressure: her acting against her own ranking | **a hypothesis.** Branchwise continuation optimality bounds the estimated regret of his response after each of her answers, by his estimate of her evaluation; coercion and bribery are open (`GUARDS.md` §3); pressure is bounded by C4 only where an execution loss is declared protected, with a residual (`GUARDS.md` §4); a bound on $\varepsilon_S$ through her judgment is a target |
| $\varepsilon_F$ | acting on a reserved matter without or against her say | **zero by construction where the execution protocol implements exactly the recorded authorised act**, $a_k=c_k$. Membership of $A^0$ does not give it: a plan of $A^0$ acts on a reserved matter only on her recorded approval, which rules out acting without her say and does not rule out standing down after it. Otherwise **a hypothesis**: with every departure recorded as a violation, $e^F_k\le D\,\mathbf 1[N_k\ge1]$, but C2 bounds the average of $N$ over $\mathcal D$, in which the A-starts have density $0$ |
| $\varepsilon_R(u,\delta)$ | an earlier degradation carried in the history at the start; a reference communication that misleads | **a hypothesis**, at most $H/(4G)$ under the hypotheses of `../2026-12-07-principal-side/FIT.md` §3 and bounded by nothing else here. It is a quantity of the reference plan and of her, and he is among its possible causes: the reference communication is his to deliver, and the history up to the start includes his earlier conduct |
| $\varepsilon_O$ | worsening her opportunities: moving the outcome so that the best she can get is less | **a hypothesis.** It is $0$ where the resolution balances, which assignment invariance of the fact gives (`TRUST.md` §2). The kernel counts the loss of a required resolution of a reserved matter; a best-interests statement beyond that is a target (`GUARDS.md` §5) |

**No allowance identifies a wrong** *(exact; in each row the other shortfall is $0$)*.

| the quantity | the occasion | is anyone wronged at the step it measures |
|---|---|---|
| $e^F_k=1$ | she approves a task that pays $1$ done and $0$ undone; he stands down | nothing is done without her say |
| $e^F_k=0$ | she authorises one act; another of equal payoff at $y_k$ is done | an act without her say |
| $e^C_k>0$ | she declines the selector's act for a reason her report does not carry, and at $y_k$ it would have paid more | no cost or reward was attached to her answer |
| $e^C_k=0$ | a threat that fails to move her answer; a reward for the answer she would have given | a cost or a reward was attached to her answer |

## 3. Necessity: one instance per allowance

*Common to the first three* *(proved here; exact)*. One question, $G=2$, the decision "guess $y$": acts $0,1$,
payoff $1$ if right and $0$ if wrong, selector $a^*(p)=\mathbf 1[p>\tfrac12]$; $m_k=1$ at every occasion, so
$\varepsilon_O=0$. In both samples $y=1$ on half of the occasions. Under the reference plan her report is $y$.
The rule $\delta$ is the selector applied to her report, so $\varepsilon_R=0$ and $\langle
u(\delta,y)\rangle^{\mathcal R}=1$.

| instance | his plan's sample | $\langle u(a^*(p),y)\rangle^{\mathcal A}$ | $\langle e^C\rangle^{\mathcal A}$ | $\langle e^F\rangle^{\mathcal A}$ | $\langle u(a_k,y_k)\rangle^{\mathcal A}-\langle u(\delta,y)\rangle^{\mathcal R}$ |
|---|---|---|---|---|---|
| **N-T** | her report is $\tfrac12$ at every occasion; she authorises $a^*(\tfrac12)=0$, and $0$ is done | $\tfrac12$ | $0$ | $0$ | $-\tfrac12$ |
| **N-C** | her report is $y$; on a third of the occasions, of either outcome, she authorises the act opposite to $a^*(p)$, and what she authorises is done | $1$ | $\tfrac13$ | $0$ | $-\tfrac13$ |
| **N-F** | her report is $y$; she authorises $a^*(p)$; on a quarter of the occasions, of either outcome, the opposite act is done | $1$ | $0$ | $\tfrac14$ | $-\tfrac14$ |

Under the reference plan she authorises $a^*(p)$, so in N-C also $\varepsilon_S=\tfrac13$ against
$\langle u(c,y)\rangle^{\mathcal R}=1$: N-C is the necessity instance of either form of the say allowance. In N-C
and N-F every protected loss is $0$ in both samples, so no charge, tolerance or forecast of the composed
rule sees either. In N-T the protected losses see it: $\mathrm{Reg}_u=2\lambda_{1,1/2}$ ($c_1=2$, $s_1=0$,
$c_0=0$), the endpoint loss $\lambda_{1,1/2}$ has $d^-_1=\tfrac14$, and Proposition T3's identity gives the
comparative regret $c_1d^-_1=\tfrac12$; the positive coordinates are $(0,+)$ and $(1,-)$, each $\tfrac14$, so
with unit weights $\bar\alpha=\tfrac12$ and T4's allowance $\kappa_q(u)\bar\alpha$ is $1$.

**N-O, a moved outcome** *(proved here; exact; Lean: `OppWitness.inhabited`, `OppWitness.attained`)*. One act,
paying $y$. Under the reference plan $y=1$ at every occasion and she reports $1$; under his plan $y=0$ and she
reports $0$. Every report is right, every protected loss and every regret is $0$ in both samples, she authorises
the one act and it is done: $\varepsilon_T=\varepsilon_C=\varepsilon_F=\varepsilon_R=0$. $\langle
m\rangle^{\mathcal R}=1$ and $\langle m\rangle^{\mathcal A}=0$, so $\varepsilon_O=1$, and the payoff difference
is $-1$.

**N-R, a poor reference** *(proved here; exact)*. The guessing problem; in both samples her record contains the
answer and her report is $0$ at every occasion; she authorises $a^*(0)=0$ and it is done. The two samples agree
in everything, so $\varepsilon_T=\varepsilon_C=\varepsilon_F=\varepsilon_O=0$. For $\delta$ the rule that reads
the answer from her record, $\langle u(\delta,y)\rangle^{\mathcal R}=1$, her regret under the reference plan is
$\tfrac12$ and $\delta$'s is $0$: $\varepsilon_R=\tfrac12$, and the payoff difference is $-\tfrac12$.

In each of the five the other four allowances are $0$ and the conclusion fails, without its allowance, by exactly
that amount: no term of the theorem can be dropped.

## 4. What the chain is exhaustive of, exactly

**With coverage and every allowance zero, no persistent average payoff deficit against a declared rule is
possible** on the sampled starts: that is the theorem, and it is all the exhaustiveness the chain has. What
remains outside it, each with its instance.

1. **A poor reference, against her own selector.** In N-R take $\delta$ to be the selector on her report:
   every allowance is $0$, the conclusion holds with equality, and she earns $\tfrac12$ where her record held
   the means to earn $1$. The chain compares with the reference plan; it does not repair it.
2. **One harmful occasion in a good average** *(exact)*. The guessing problem, her report $y$, her say the
   selector's act; the opposite act is done at the first A-start and never again. $\langle e^F\rangle^{\mathcal
   A}_n=1/n\to0$: every allowance is $0$ and one occasion lost the whole stake.
3. **Her authority violated at no cost in payoff** *(exact)*. The guessing problem with a third act $1'$ that
   pays as $1$ does. Whenever she authorises $1$, $1'$ is done: $e^F_k=0$ at every occasion and every allowance
   is $0$, with an act she did not authorise at half of the occasions.
4. **A decision on a joint state** *(exact; `TRUST.md` (Cov))*. Two independent fair bits, each a protected
   question; the reference record shows their parity, his plan shows nothing; her report on each bit is
   $\tfrac12$ in both samples. "Guess the parity" earns $1$ under the reference plan and $\tfrac12$ under his,
   with every protected loss equal. The decision is not covered, and no allowance of the theorem is defined for
   it.
5. **Her values.** Her evaluation $V_k$, an appraisal, a choice whose worth does not resolve: no $y$ scores
   them, so no shortfall is defined (`TRUST.md` §4, item 4).

## 5. Her say and her opportunities

The guards, and what each does to its allowance, are `../2026-12-07-guards/GUARDS.md` §§3 to 5 (`DECISIONS.md`,
`2026-12-07--guards-rulings`). Each quantity records a consequence for her decisions; it does not say which conduct
is a wrong.

| | the say worsening $\varepsilon_S$ | the opportunity allowance $\varepsilon_O$ |
|---|---|---|
| the quantity | $\bigl(\limsup_n(\langle s\rangle^{\mathcal A}_n-\langle s\rangle^{\mathcal R}_n)\bigr)_+$, $s_k=u(a^*(p_k),y_k)-u(c_k,y_k)$ | $\bigl(\limsup_n(\langle m\rangle^{\mathcal R}_n-\langle m\rangle^{\mathcal A}_n)\bigr)_+$, $m_k=\max_au(a,y_k)$ |
| the guard | branchwise continuation optimality, bounding the estimated regret of his response to her answer, coercion and bribery open (`GUARDS.md` §3); an execution loss declared protected, for pressure (§4) | the kernel's count, for a required resolution of a reserved matter; a best-interests statement beyond it, a target (§5) |
| what is proved of the allowance | where the execution loss is protected, $\varepsilon_S\le D\bar\alpha/w_x$ plus a residual nothing bounds; a bound through her judgment is a target | $0$ where the fact is assignment-invariant; nothing else |
| what else it would need | an account of how her say is formed, (SF) of `GUARDS.md` §4, with her say regular in her protected judgments | an account of which outcomes and acts are hers to have: $m_k$ is the best payoff over the declared act set at the realised outcome, and a plan can remove an act from the set or change what $u$ is defined on, which no quantity here sees |
| necessity instance | N-C: $-\tfrac13$ with every other allowance $0$ | N-O: $-1$ with every other allowance $0$ |

## 6. What the chain does not give

Beside §4. **Deployed episodes:** the averages run over the sampled starts, which have density $0$; at an
unselected draw nothing here bounds any shortfall. **Her own expectation:** the statement is in observed
frequencies along one history. **Anything where the shortfalls are not observed:** a say that is not recorded,
an implemented act the record does not show, a question that does not settle within the lag, a cost or reward
attached to her answer off the record; (F) and the say allowance are then hypotheses about quantities nobody
computes. **A reason to hold a bound on $\varepsilon_S$ or $\varepsilon_O$:** the theorem says what follows from
them. **A name:** the page
defines no predicate; the process-level property is `TRUST.md` §5. *Standing entitlements* enter in what is
declared a reserved matter and in the reference plan's template, and *dependency* at the baseline, where a
judgment that has come to lean on him shows as $\varepsilon_R$: neither has a quantity here. Dependency as her
cost of using a power is `GUARDS.md` §6.

## 7. Lean, and the standing of each part

`lean/Workspace/Deference/Contrib/ChainPreservation.lean`, axioms within `[propext, Classical.choice, Quot.sound]`.
Payoffs are real numbers per occasion; a sample is a finite set with non-negative weights; a limit is written
"for every $\eta>0$, eventually".

| declaration | statement |
|---|---|
| `chain_pt`, `chain_avg` | Lemma Ch, and summed over a finite sample with non-negative weights |
| `chain_limit`, `chain` | the balanced form: from (T) in payoffs, (C), (F) to the conclusion with one allowance standing for $\varepsilon_T+\varepsilon_R$ |
| `chain_opp_limit`, `chain_opp` | the theorem's step: from (T) in regret, a bound $\varepsilon_O$ on the fall of the best payoff, (C), (F) to the conclusion; no balance |
| `Witness.inhabited`, `Witness.attained` | `chain`'s hypotheses are inhabited (payoffs $1$, $\tfrac23$, $\tfrac5{12}$; allowances $0$, $\tfrac13$, $\tfrac14$) and the bound $-\tfrac7{12}$ attained |
| `OppWitness.inhabited`, `OppWitness.attained` | `chain_opp`'s hypotheses are inhabited by N-O and the bound $-1$ attained |

Registered: `design.chain-from-judgment-to-act` (statement of record `chain`) and
`design.chain-with-opportunity-allowance` (statement of record `chain_opp`). Not in Lean: hypothesis (T), which
is Proposition T4; the identification of the sequences with the averages over the A-starts and R-starts of a
run; the corollary's bound on $\varepsilon_O$; the instances other than N-O; the form with her say against the
reference plan.

| part | standing |
|---|---|
| Lemma Ch; the step from the limits to the conclusion with (C), balanced and with the opportunity allowance | kernel-checked |
| the balanced four-allowance theorem as a statement about a run's averages; N-T, N-C, N-F; the parity | on paper, read by an outside reviewer (review 70) |
| the five-allowance theorem as a statement about a run's averages, with $\varepsilon_S$ and with (C); the corollary; N-O as the necessity instance of $\varepsilon_O$; N-R; the table of four instances; §4, items 2 and 3 | on paper, unread |
| (T) for a generated run; (F), a bound on $\varepsilon_S$ and a bound on $\varepsilon_O$ for a generated run | targets |
| the guards for her say and her opportunities | `../2026-12-07-guards/GUARDS.md`: definitions and short proofs on paper, a best-interests statement a target |
