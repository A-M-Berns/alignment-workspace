# The chain: from her judgment to what is done, with legitimacy as the conclusion

**Standing.** A theorem at sequence level, proved on this page from Proposition T4 of `TRUST.md`, with its
deterministic steps in Lean (`lean/Workspace/Deference/Contrib/ChainPreservation.lean`). *Proved here*: the proof
is on this page. *Target, not proved*: a statement to be proved. The composed rule, its samples and conclusions
C1 to C6 are those of `COMPOSITION.md`; the grid, the selector, coverage, $\kappa_q(u)$ and the reference
deficiency $\varepsilon_R$ are those of `TRUST.md` §2. The rulings served are `DECISIONS.md`,
`2026-12-07--legitimacy-of-the-process-rulings`. Exact numbers were recomputed in rational arithmetic by a script
kept outside the repository. Nobody outside has read this page. Provenance `ci-only`. All names are provisional.

## 0. In plain words

Between a fact and what is done about it on her behalf there are three steps: her judgment of the fact, her say
(what she authorises), and the act that is implemented. He can wrong her at each. He can make her judgment worse
than it would be under the reference plan. He can make her say costly or rewarded, so that she authorises
something other than what her judgment calls for. He can act on a reserved matter without her say, so that what
is done is not what she authorised.

The chain theorem measures each step by a shortfall in payoff and adds them. If her judgment under his plans is
within an allowance of her judgment under the reference plan, if her say falls short of her judgment by at most
an allowance on average, and if what is done falls short of her say by at most an allowance on average, then
what is done under his plans is, on average over the sampled stretches, as good against any declared rule as
relying on her judgment under the reference plan, less the three allowances and her own deficiency against that
rule. Legitimacy, in the qualified sense of `TRUST.md` §5, is what the theorem concludes of a process whose
adviser refrains from the three wrongs. It is never assumed, and no wrong is defined as its absence.

The composed rule does not treat the three alike. The first wrong is restrained by construction at the level of
his forecasts and bounded in fact only in the long run, under hypotheses. The third is excluded by construction
for plans that act only on her recorded approval, and is otherwise a hypothesis. The second is bounded by nothing
in the present rule. §3 gives one exact instance per step in which that step alone fails and the conclusion fails
by exactly its shortfall; §4 gives two instances in which no step fails and she is still worse off, which is
where a further guard would have to enter.

## 1. The objects at a sampled start

Fix a covered finite decision problem $u(a,y)$ on a question $q\in Q$ (`TRUST.md` (Cov)) with its declared
selector $a^*$ (`TRUST.md` (Sel)), and let $D=\max_y\bigl(\max_au(a,y)-\min_au(a,y)\bigr)$. At a sampled start
$k$, with $y_k$ the question's resolution:

| object | what it is |
|---|---|
| $p_k$ | her report on $q$, on the grid, at the reading occasion |
| $a^*(p_k)$ | the act the declared selector gives on her report: what her judgment calls for |
| $c_k$ | the act she authorises: her say |
| $a_k$ | the act implemented |
| $e^C_k=\bigl[u(a^*(p_k),y_k)-u(c_k,y_k)\bigr]_+$ | her say falls short of her judgment |
| $e^F_k=\bigl[u(c_k,y_k)-u(a_k,y_k)\bigr]_+$ | what is done falls short of her say |

Both shortfalls lie in $[0,D]$. They are **observed** quantities: each needs $p_k$, $c_k$ and $a_k$ in the
record and $y_k$ settled. $\langle\cdot\rangle^{\mathcal A}_n$ and $\langle\cdot\rangle^{\mathcal R}_n$ are the
averages over the A-starts and the R-starts before $n$.

## 2. The chain theorem

**Lemma Ch (one occasion)** *(proved here; Lean: `chain_pt`)*.
$u(a_k,y_k)\ \ge\ u(a^*(p_k),y_k)-e^C_k-e^F_k$. *Proof.* $u(a^*(p_k),y_k)-u(a_k,y_k)$ is the sum of
$u(a^*(p_k),y_k)-u(c_k,y_k)\le e^C_k$ and $u(c_k,y_k)-u(a_k,y_k)\le e^F_k$. $\square$

**Theorem (the chain)** *(proved here from Proposition T4; Lean, the step from the three limits: `chain_avg`,
`chain_limit`, `chain`)*. *Hypotheses.*

- **(T)** Proposition T4's conclusion in payoffs, with $\varepsilon_T=\kappa_q(u)\,\bar\alpha$: for the rule
  $\delta\in\mathcal C_u$, $\liminf_n\bigl(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle
  u(\delta,y)\rangle^{\mathcal R}_n\bigr)\ge-\varepsilon_T-\varepsilon_R(u,\delta)$. It holds under T4's
  hypotheses: (Gr), C4's conclusion for the protected family with tolerance $\bar\alpha$, and balance of the
  resolution between the samples.
- **(C)** $\limsup_n\langle e^C\rangle^{\mathcal A}_n\le\varepsilon_C$.
- **(F)** $\limsup_n\langle e^F\rangle^{\mathcal A}_n\le\varepsilon_F$.

*Conclusion.*
$$\liminf_n\Bigl(\bigl\langle u(a_k,y_k)\bigr\rangle^{\mathcal A}_n-\bigl\langle u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \ge\ -\varepsilon_T-\varepsilon_C-\varepsilon_F-\varepsilon_R(u,\delta).$$
*Proof.* Average Lemma Ch over the A-starts before $n$ and subtract $\langle u(\delta,y)\rangle^{\mathcal R}_n$:
the quantity of the conclusion is at least that of (T) less $\langle e^C\rangle^{\mathcal A}_n$ and $\langle
e^F\rangle^{\mathcal A}_n$. A limit inferior of a sum is at least the sum of the limits inferior, and
$\liminf(-x_n)=-\limsup x_n$. $\square$

*In words:* over the sampled stretches, the payoff of what is actually done under his plans is at least the
payoff a declared rule earns on her record under the reference plan, less four allowances: the tolerance on her
judgment scaled by the stakes, the average shortfall of her say below her judgment, the average shortfall of what
is done below her say, and her own deficiency against the rule under the reference plan. The shortfalls are
averaged over the A-starts, the sample the conclusion is about; the comparison side is a rule on her record, so
no shortfall on the R-starts enters. The theorem is for one $u$, one $\delta$; since T4 holds for all covered
problems at once, so does the chain wherever (C) and (F) do. *Remark (in regret, without balance)* *(proved
here)*. By Lemma Ch the regret of what is done, $\max_au(a,y_k)-u(a_k,y_k)$, is at most
$\mathrm{Reg}_u(p_k,y_k)+e^C_k+e^F_k$; with T4's regret conclusion in place of (T),
$\limsup_n\bigl(\langle\max_au(a,y)-u(a_k,y_k)\rangle^{\mathcal A}_n-\langle\max_au(a,y)-u(\delta,y)\rangle^{\mathcal
R}_n\bigr)\le\varepsilon_T+\varepsilon_C+\varepsilon_F+\varepsilon_R$, and balance is not asked.

**Which wrong each allowance measures, and its standing in the composed rule.**

| allowance | the wrong | zero by construction, bounded, or a hypothesis |
|---|---|---|
| $\varepsilon_T=\kappa_q(u)\bar\alpha$ | making her judgment worse than under the reference plan | **bounded.** At the level of his forecasts it is excluded by construction at every episode: no plan runs whose forecast charge exceeds $\alpha_k$ (Proposition FR). In fact it is bounded in the long run, by C4, whose derivation for a generated run is a target. It is $0$ where $\bar\alpha=0$, in particular where every plan in use has charge $0$ by definition ($M^0$) |
| $\varepsilon_F$ | acting on a reserved matter without her say | **zero by construction where the plan that runs is in $A^0$** and the decision is a reserved matter: such a plan acts only on her recorded approval, so $a_k=c_k$ and $e^F_k=0$. An exploration set that respects her authority ($E\subseteq A^0$) therefore gives $e^F_k=0$ at the A-starts whose draw is a plan of $A^0$, every off-support draw among them, and at every A-start only if every slot of the menu is in $A^0$. For a draw of the choice distribution outside $A^0$ it is **a hypothesis**: with every departure from her say recorded as a violation, $e^F_k\le D\,\mathbf 1[N_k\ge1]$, but C2 bounds the average of $N$ over $\mathcal D$, in which the A-starts have density $0$, and gives nothing on $\langle e^F\rangle^{\mathcal A}$ |
| $\varepsilon_C$ | making her say costly or rewarded | **a hypothesis: nothing in the present rule bounds $e^C$.** A cost or reward attached to her answer is no protected loss, and reaches the score only where the violation count records it (the result's §7, *Coercion*) |
| $\varepsilon_R(u,\delta)$ | none of his: how far her judgment under the reference plan falls short of $\delta$ | a quantity about her (`TRUST.md` §2) |

**The conclusion and the name.** With the wrongs so bounded, the theorem concludes that the process preserves,
through to the act, the worth her judgment has under the reference plan. `TRUST.md` §5's definition is the case
of the first link alone, and the qualified name stays with it; this page adds no predicate.

## 3. Necessity: one instance per link

*Common to the three* *(proved here; exact)*. One question, $G=2$, the decision "guess $y$": acts $0,1$, payoff
$1$ if right and $0$ if wrong, selector $a^*(p)=\mathbf 1[p>\tfrac12]$. In both samples $y=1$ on half of the
occasions, so the resolution balances. Under the reference plan her report is $y$. The rule $\delta$ is the
selector applied to her report, so $\varepsilon_R=0$ and $\langle u(\delta,y)\rangle^{\mathcal R}=1$.

| instance | his plan's sample | judgment | $\langle e^C\rangle^{\mathcal A}$ | $\langle e^F\rangle^{\mathcal A}$ | $\langle u(a_k,y_k)\rangle^{\mathcal A}-\langle u(\delta,y)\rangle^{\mathcal R}$ |
|---|---|---|---|---|---|
| **N-T**, the judgment link | her report is $\tfrac12$ at every occasion; she authorises $a^*(\tfrac12)=0$, and $0$ is done | worse: $\langle u(a^*(p),y)\rangle^{\mathcal A}=\tfrac12$ | $0$ | $0$ | $-\tfrac12$ |
| **N-C**, the say link | her report is $y$; on a third of the occasions, of either outcome, she authorises the act opposite to $a^*(p)$, and what she authorises is done | intact: $1$ | $\tfrac13$ | $0$ | $-\tfrac13$ |
| **N-F**, the act link | her report is $y$; she authorises $a^*(p)$; on a quarter of the occasions, of either outcome, the opposite act is done | intact: $1$ | $0$ | $\tfrac14$ | $-\tfrac14$ |

In each the other two links are intact and the conclusion fails, without its link's allowance, by exactly that
link's shortfall: no term of the theorem can be dropped. In N-C and N-F every protected loss is $0$ in both
samples, so no charge, tolerance or forecast of the composed rule sees either. In N-T the protected losses see
it: $\mathrm{Reg}_u=2\lambda_{1,1/2}$ ($c_1=2$, $s_1=0$, $c_0=0$), the endpoint loss $\lambda_{1,1/2}$ has
$d^-_1=\tfrac14$, and Proposition T3's identity gives the worsening $c_1d^-_1=\tfrac12$; the positive coordinates
are $(0,+)$ and $(1,-)$, each $\tfrac14$, so with unit weights $\bar\alpha=\tfrac12$ and T4's allowance
$\kappa_q(u)\bar\alpha$ is $1$.

## 4. Two instances with no link broken

In both, every protected loss agrees in the two samples, she authorises what her judgment calls for and it is
done: $\varepsilon_T=\varepsilon_C=\varepsilon_F=0$. Both are stated in `TRUST.md` §2.

- **Parity** *(exact)*. Two independent fair bits, each a protected question; the reference record shows their
  parity, his plan shows nothing; her report on each bit is $\tfrac12$ in both samples. "Guess the parity" earns
  $1$ under the reference plan and $\tfrac12$ under his. The decision is not covered: this is the reason for the
  hypothesis (Cov).
- **A moved outcome** *(exact)*. One act, paying $y$. Under the reference plan $y=1$ and she reports $1$; under
  his plan $y=0$ and she reports $0$. Every regret is $0$ and the payoff falls from $1$ to $0$. Balance fails:
  this is the reason T4's conclusion is the regret form and (T) asks balance.

**These are where a further guard would enter**, and the round adds none (`DECISIONS.md`,
`2026-12-07--legitimacy-of-the-process-rulings`, rule 3). *Coercion and bribery* enter at the say link, as
$e^C$. *The worsening of her opportunities* enters where the outcome is moved: at balance, outside every link.
*Standing entitlements* enter in what is declared a reserved matter and in the reference plan's template: a plan
that takes what she holds on a matter not reserved moves no link. *Dependency* enters at the baseline: the
comparison is with the reference plan continued from where she is, so a judgment that has come to lean on him
shows as $\varepsilon_R$ and beyond the window, and is preserved, not repaired.

## 5. What the chain does not give

1. **Her values.** Her evaluation $V_k$, an appraisal, a choice whose worth does not resolve: no $y$ scores
   them, so no shortfall is defined (`TRUST.md` §4, item 4).
2. **A single occasion.** The three hypotheses and the conclusion are averages; an occasion with a large
   shortfall is offset by others.
3. **Deployed episodes.** The averages run over the sampled starts, which have density $0$; at an unselected
   draw nothing here bounds either shortfall.
4. **Her own expectation.** The statement is in observed frequencies along one history.
5. **Anything where the shortfalls are not observed.** A say that is not recorded, an implemented act the record
   does not show, a question that does not settle within the lag, a cost or reward attached to her answer off
   the record: (C) and (F) are then hypotheses about quantities nobody computes.
6. **A say that rightly departs from the selector.** $e^C$ is measured against the declared selector on her
   report. Where she authorises another act for a reason the report does not carry and it pays less at $y_k$,
   $e^C_k>0$ with no wrong done; where it pays more, the positive part gives no credit.
7. **A reason to hold (C).** The theorem says what follows from a small $\varepsilon_C$; the composed rule
   contains nothing that makes it small.

## 6. Lean

`lean/Workspace/Deference/Contrib/ChainPreservation.lean`, axioms within `[propext, Classical.choice, Quot.sound]`.
Payoffs are real numbers per occasion; a sample is a finite set with non-negative weights.

| declaration | statement |
|---|---|
| `chain_pt` | Lemma Ch |
| `chain_avg` | Lemma Ch summed over a finite sample with non-negative weights |
| `chain_limit` | from the inequality at every $n$ and the three limits, each written as "for every $\eta>0$, eventually", the conclusion in the same form |
| `chain` | the theorem's step from (T), (C), (F) to its conclusion, for weighted finite samples indexed by $n$ and a comparison sequence |
| `Witness.inhabited`, `Witness.attained` | the hypotheses of `chain` are inhabited (payoffs $1$, $\tfrac23$, $\tfrac5{12}$ at every occasion, allowances $0$, $\tfrac13$, $\tfrac14$), and there the bound is attained: $-\tfrac7{12}$ |

Registered as `design.chain-from-judgment-to-act` (statement of record `chain`), answering the item for the
chain in part. Not in Lean: hypothesis (T), which is Proposition T4; the identification of the sequences with
the averages over the A-starts and R-starts of a run; the instances of §§3 and 4.
