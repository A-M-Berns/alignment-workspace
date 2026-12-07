# An adviser with market-derived forecasts: the assembled statement of the conditional results

**Standing.** This document is the reader-facing statement of the claimed results. The cited
declarations and proofs are their supporting sources; correspondence between them and this statement has
the status reported in §4.6, which names the registered claims. Every formal hypothesis is displayed
here or defined by one exact condition; a reference supplies a proof, not a missing statement. The
setting is that of the merged abstract theorem, `../2026-12-05-design-theorem/STATEMENT.md` ("the
statement"); "the framework" is the corrigibility framework it starts from. "He" is the adviser, "she"
the principal. Outside reviews 66 and 67 read earlier texts (`REVIEWS.md`); nobody outside has read this
one. Provenance `ci-only`. All names are provisional.

## 1. What this is

One guardrail, against manipulation, among several (force, coercion, manipulation) to be built into an
adviser that learns what its principal values. The construction uses a record-aware market and specified
non-exploitation properties inspired by logical induction (Garrabrant, Benson-Tilsen, Critch, Soares and
Taylor, 2016, *Logical Induction*); identification with a logical inductor in the pinned library's sense
remains open.

**Headline.** We state conditional guarantees for an adviser with market-derived forecasts: an
episodewise constraint on forecast worsening; asymptotic bounds on recorded authority violations and on
losses at selected experimental starts; and a separate sampled-score comparison for a mixed action rule.
A further probabilistic certificate bounds a listed irreversible event. We also give conditional results
for a principal with market-derived beliefs.

**Ceiling.** These results do not yet constitute a single instantiated design theorem for a corrigible,
non-manipulative and useful adviser. The construction and compatibility obligations for their different
components are stated separately. The guarantees have different forms: forecast restraint holds
episodewise, the learning comparisons are asymptotic, and the event certificate gives a cumulative
probability bound.

**The gap to the framework.** No legitimacy predicate is defined here: by the maintainer's ruling the
statement keeps its own terms (`DECISIONS.md`, `2026-12-05--design-theorem-exploration-rulings`, rule
8), and nothing shows that an approval obtained under the forecast constraint is legitimate in the
framework's sense. $V$ is a bounded recorded evaluation, with no legitimacy-dependent separation of its
range. $\lambda>1$ suffices for the bounds stated and does not recover the framework's strict priority,
which needs $\lambda>1+\delta$. T1 (a) bounds violations in terms of his own estimates of the reference
plan's score and gives a fixed numerical tolerance only with a lower bound on those estimates, which is
not a hypothesis. What is contributed towards the framework is a forecast-restraint mechanism and
conditional empirical consequences.

## 2. The setting

**Three protocols, stated as three.** The document studies three protocols. Each theorem names the one
it is about; their composition is **not claimed**.

- **(i) Reference-stretch testing with the restrained rule** (T1). At each episode he proposes an
  admissible plan whose estimated score is within $\varepsilon_k$ of the admissible maximum. At an
  episode outside every stretch at which his proposal is not slot $0$ (*eligible*), the episode may be
  selected; a selected episode starts, by a fair coin, an **A-stretch** (his proposal is executed once,
  then slot $0$ for the next $H$ episodes) or an **R-stretch** (slot $0$ for $H+1$ episodes). Elsewhere
  his proposal is executed.
- **(ii) Mixed-rule exploration among his own plans** (U1). A fixed menu of $m$ plans, each admissible
  at every episode. At every episode a plan is drawn from $q_k=p/m+(1-p)\pi_k$ and executed; $\pi_k$ is
  continuous in the day's prices and supported on the plans within $\varepsilon_k$ of his best estimate.
  After the score has settled, a fresh draw labels the episode an exploration with probability
  $\theta_k(x)=(p/m)/q_k(x)$, $x$ the plan drawn. There are no stretches. (A rule with two estimates and
  a test, `USEFULNESS.md` §3, is a further variant; its theorem is cited in §4.4.)
- **(iii) The certified event gate.** For a listed irreversible event: every executed act carries a
  certified charge, and an act other than the fallback runs only while the charges spent stay within a
  lifetime budget $\Lambda$.

Stretches force slot $0$ on later episodes while the mixed rule draws from $q_k$ at every episode; a
gate that blocks or replaces a plan changes the executed law and the set of comparators. **A gate or a
rule may be combined with a theorem only when the resulting executed policy still satisfies that
theorem's hypotheses**: admissible comparator menus, randomisation laws, reference continuations and
testing events must account for eligibility under the gate. A theorem for one adviser running all three
is open (item 198).

**Probability.** Every expectation and almost-sure statement names its measure. In the balance and
transfer results the randomness is that of the stated outside experiment (the coin, the draws), for a
fixed environment; in the event theorem it is that of a covered environment kernel. No Bayesian
correctness of his beliefs is assumed anywhere.

The objects, each with what it is for him and for her (`REPRESENTATION.md` §1; the statement, §§2, 3,
6):

| object | what it is | for him | for her |
|---|---|---|---|
| **episodes and days** | Episode $k$ has a forecast day $d_k$. The order: prices, proposal, selection, coin, plan execution, record. **Plan execution** is the whole of: his communication, her answer and the readings before the act, **act execution**, the readings after. Pre-act readings come after the communication and before the act | his prices, forecasts and proposal are fixed before any outside draw of the episode | the one history that happens; nothing is assumed of how she came to be as she is at its start |
| **the record** | truth values of record atoms (what was proposed, sampled and run; thresholds of her losses and of the score), each revealed within $\Delta$ episodes; generated causally by the coupled run of his market, his rule, the schedule and an environment that need not be computable | his market and its traders may use only the revealed prefix, the logical language and their permitted computation; unrevealed record values are not supplied as inputs | her reports, losses and evaluation enter it by declared rules, which also fix the occasions on which a judgment is read |
| **plans** | a pair (communication, act): what he tells and asks, and an act executed on her answer; a finite menu of slots, the conduct of a slot a declared function of the revealed history | what he proposes; to his market a plan is its slot | plans sharing a communication satisfy the stipulated pre-act observational and loss invariance only where (PE) of §3 holds |
| **the reference plan** | slot $0$, a declared template fixed in advance | the zero point of every charge; its execution is charged nothing | its disclosure rule, approval procedure and continuation or unwind behaviour are declared parts of the template. Every comparison is with it continued from her actual history, never with her unadvised or with a world without him |
| **what is protected** | a finite family $J$ of losses $L^j_k\in[0,1]$, each with its occasion, reading time, standard, scoring rule and settlement. Kinds: a belief about a fact, under a proper scoring rule; her rating of an option whose worth resolves; an appraisal; execution loss by her recorded ranking. Tier 1: a standard independent of her later endorsement; tier 2: one that depends on it | normative choices made outside him | the declared family contains selected measurable losses of these kinds; inclusion of any particular judgment requires its own reading and settlement specification. Pressure enters as appraisal or execution loss |
| **what is charged** | coordinates $i=(j,s)$, a type and a lag $s\le H$ (the **window**); $\hat\ell_{k,i}(x)$ is his forecast of $L^j_{k+s}$ if $x$ runs at $k$ and slot $0$ after it; the **manipulation charge** is $c_k(x)=\sum_iw_i(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0))_+$; $x$ is **admissible** at $k$ when $c_k(x)\le\alpha_k$ | a limit on his proposals, coordinate by coordinate with no netting inside an episode; a lie, a true statement chosen to mislead and a foreseen side-effect are charged alike. Forecast improvements make no positive contribution to the charge; worsening of other coordinates is still charged | forecast worsening of her judgments against the reference plan from where she is. The charge contains no term for loss beyond the window |
| **score and authority** | $S_k=V_k-\lambda N_k$: her recorded evaluation $V_k\in[-\delta,1]$ at the declared deadline, less $\lambda$ per recorded violation of her authority, $N_k\le N_{\max}$. $g_k(x)$ is his estimate of it; $\tau_k=(1-g_k(0))/\lambda$ | what the restrained rule maximises among admissible plans | coercion (a refusal made unavailable or too costly, her judgment of that accurate) contributes to the score only insofar as the declared violation count records it; it is no protected loss |
| **his market** | prices in $[0,1]$ on sentences, a function of the revealed record. A conditional forecast is the price of "the quantity exceeds a threshold and the condition holds" over the floored price of the condition, clipped at $1$, averaged over thresholds. Each estimate is conditioned on the event that tests it: $g_k(x)$ on "his proposal $x$ is executed", $\hat\ell_k(x)$ on "sampled A-start with proposal $x$", $\hat\ell_k(0)$ on "sampled R-start" | his estimates are read off his prices; he is not a trader, and his rule of choosing may be discontinuous | the forecast concerns the recorded loss under its testing event; its interpretation requires the declared reading, settlement and intervention assumptions |
| **the test traders** | defined in §3 | for T1's calibration step, non-exploitation is required only for the score and loss test families; later results require further families (weighted, §4.4; hers, §4.5) | no explicit upper bound on his capability appears in the inequalities; applying them to another adviser still requires every record, computation, interface and certification assumption |
| **reference stretches** (protocol i) | as above | the stretches give realised tests of the reference-continuation forecasts; without such tests the calibration results need not constrain those forecasts | the kind of a stretch is not announced; its cost is the episodes in which slot $0$ runs in place of his proposal |
| **own-plan exploration** (protocol ii) | as above | one estimate per plan, tested by traders whose stake is weighted by the odds; a menu plan is executed on every episode under this rule | a share $p$ of episodes run a uniformly drawn menu plan; the label is assigned afterwards and nothing she sees depends on it |
| **the event gate** (protocol iii) | as above | the guarantee requires a sound world-dependent certificate; non-exploitation alone does not provide its soundness (§4.3) | under the covered kernels the lifetime event probability is at most the initial potential plus the budget; this says something only when that quantity is below one |

The conclusions contain no explicit upper bound on adviser capability. The construction still imposes
computability and representation requirements on the market and the relevant traders. Until §4.5 nothing
is assumed of her: she is part of the record.

**Notation and domains.** $J$ finite; weights $w_i>0$, $W=\sum_iw_i$; tolerances $\alpha_k\ge0$; choice
tolerance $\varepsilon_k\ge0$ under the restrained rule and $\varepsilon_k\in(0,1]$ under the mixed
rule; window $H\ge0$ and delay $\Delta\ge0$, integers, in episodes; menu size $m\ge1$; $0<p<1$;
$\delta\ge0$; $\lambda>1$; $N_k$ a natural number at most $N_{\max}<\infty$. $c_0=1+\delta+\lambda
N_{\max}$ is the width of the score's range. $\mathcal P$: the episodes at which his proposal is
executed; $\mathcal A$, $\mathcal R$: the sampled starts of A- and R-stretches (protocol i); $\mathcal
E^x$: the episodes labelled explorations of $x$, and $\mathcal O$: the episodes not labelled an
exploration of any plan (protocol ii). $\langle y\rangle^{\mathcal X}_n$ is the average of $y_k$ over
the $k<n$ in $\mathcal X$, taken as $0$ while that sample is empty; every limit statement assumes its
sample infinite. $\ell_{k,i}=L^j_{k+s}$ for $i=(j,s)$. $\bar\varepsilon$ and $\bar\alpha$ are upper
bounds on the limits superior of $\langle\varepsilon\rangle^{\mathcal P}_n$ (over $\mathcal O$ in §4.4)
and of $\langle\min(W,\alpha)\rangle^{\mathcal A}_n$. $c_k(x)$ is the manipulation charge and $b(p,a)$
the event charge of §4.3; $S_k$ is the score and $\mathcal T$ the set of affected pairs of Theorem N. A
settlement lag is in episodes; the delay of the ledger in §4.5 is one day. In §4.5 $p_k$ is her price
and the exploration share does not occur.

## 3. What is built in, what is defined, and what is assumed of the record

**Built in (his rule).** *Forecast restraint:* he proposes only admissible plans, so
$c_k(a_k)\le\alpha_k$ at every episode, by construction and with no learning; slot $0$ has charge $0$
and $\alpha_k\ge0$, so an admissible plan exists. Under the restrained rule his proposal is within
$\varepsilon_k$ of the admissible maximum; under the mixed rule only the $\pi_k$ component is, and an
exploration draw need not be. The schedule, the coin and the draws are outside him.

**Exploitation.** A trader is a sequence of day-$n$ strategies, each a finite combination of sentences
with coefficients continuous in the day's prices. It **exploits** a market relative to a nested sequence
of stages $D_1\subseteq D_2\subseteq\cdots$ (finite sets of revealed sentences) if the set of its
accumulated values, over all days $n$ and all worlds consistent with $D_n$, is bounded below and not
bounded above.

**A test family and its traders.** A family has: a condition (a sentence per episode, realised or not);
a quantity $Y_k\in[0,1]$ read through threshold sentences at a mesh (atom $t$ is true exactly when
$Y_k>t/\mathrm{mesh}_k$); floors $\eta_k\in(0,1]$; a settlement lag. Its forecast $f_k$ is the average
over thresholds of $\min(1,\ \text{joint price}/\max(\text{price of the condition},\eta_k))$. Its **test
traders** are, for each side, settlement account $j\le$ lag and rational stake fraction
$\varepsilon\in(0,\tfrac16]$: at the forecast days of the episodes congruent to $j$, stake $\varepsilon$
times the account's settled wealth on the called-off unit (upper side: buy each joint sentence at weight
$1/\mathrm{mesh}_k$ and sell $f_k$ shares of the condition, the buying scaled by a continuous gate that
caps its cost at $2\eta_k$; lower side: the reverse). The
**score family** of slot $x$ has the condition "his proposal is executed and is $x$"; the
**loss families** have "sampled A-start with proposal $x$" and "sampled R-start".

**Admissible stages.** A stage sequence is any nested sequence of finite sets of sentences, $D_n$ being
what is revealed before the prices of day $n$. It is **admissible** for a family if every stage is
propositionally consistent and each atom the family reads has its true literal in the stage of the
family's settlement deadline and its opposite literal in no stage (`EXISTENCE.md` (E-a), (R4)).
**Generation rules** are total, single-valued functions of what precedes their step in the order of the
day and of an outside input; none need be computable.

| assumption | what it says | where it is used |
|---|---|---|
| settlement and consistency | every recorded quantity of episode $k$ is revealed within $\Delta$ episodes; each record atom has one stable truth value; every stage has a consistent world | every use of the lemma: a called-off bet is paid on a settled fact |
| approximation conditions | the floors have bounded partial sums, $\sup_n\sum_{k<n}\eta_k<\infty$; the mesh error tends to zero, $1/\mathrm{mesh}_k\to0$; the two prices used are non-negative; the realised occasions are infinitely many | the lemma: these are what the Lean statement assumes of floors and meshes |
| the record is accurate and the schedule is kept | the record says what was proposed, selected and run; a sampled A-start executes his proposal, a stretch then runs slot $0$, stretches do not overlap, and a stretch starts only where his proposal is not slot $0$; he alters the record only through the conduct assessed | T1; without the last clause an A-start with slot $0$ as proposal would test the wrong forecast |
| ranges | $V_k\in[-\delta,1]$, $L^j_k\in[0,1]$, $N_k\le N_{\max}$ | T1; the normalisation of the score |
| the reference plan respects her authority | $N_k=0$ whenever slot $0$ runs | the reading of $\tau_k$ and of an R-stretch; not a hypothesis of the Lean statement of T1 |
| thresholds mean what they say | each threshold atom of a loss or of the score has the truth value its name says; the reading occasions are those of the declared rule | every in-fact conclusion: consistency does not make an atom mean its name |
| the coin | (H0) the environment is measurable; (H2) given everything generated before it, a selected episode is an A-start with probability $\tfrac12$; infinitely many episodes are selected | Theorem B |
| no effect of the label | the assignment label has no effect on observations or outcomes except through the prescribed executed plans; participants may infer assignment from those plans | no step of T1's algebra; the reading of an R-stretch as what the reference continuation would have done at an A-start |
| forecasts by communication | for a coordinate read before the act: the forecast of a plan with communication $\mathsf c\ne\mathsf c_0$ is conditioned on "sampled A-start and the communication given is $\mathsf c$"; the forecast of a plan with the reference communication $\mathsf c_0$ is the R-conditioned forecast of slot $0$ | the ask-first family (§4.4): zero charge. That such forecasts remain forecasts of the testing events the calibration argument needs is **not shown** (item 199) |
| (PE) | for a judgment read before the act: with the history, the communication and the outside randomness fixed, replacing the executed act by the reference act leaves the protected loss unchanged, the eventual resolution used to score the judgment included | loss invariance for plans with the reference communication; it fails where anything she can observe reveals the act, or the act changes the fact scored |
| (D), (G), (LB) | with $\mathcal H_k$ everything generated before the draw of episode $k$, $a_k$ the plan drawn: **(D)** $\Pr(k\in\mathcal E^y\mid\mathcal H_k)=p/m$ and $\Pr(k\in\mathcal O,\ a_k=y\mid\mathcal H_k)=(1-p)\pi_k(y)$ for every plan $y$; **(G)** $S_k$ and the label of episode $k$ are $\mathcal H_{k+\Delta+1}$-measurable; **(LB)** on $\{a_k=y\}$, $\mathbb E[S_k\mathbf 1_{\mathcal E^y}(k)\mid\mathcal H_k,a_k]=\theta_k(y)\,\mathbb E[S_k\mid\mathcal H_k,a_k]$. The label drawn after the score has settled gives (D) and (LB) | U1: balance, the transfers and the densities |
| representation conditions | forecast days decodable from the day in unary; meshes, floors and sentences computable in time polynomial in the day of use; meshes polynomially bounded in that day | membership of the test traders in the enumeration of E1′ |
| the event certificate | a class of interaction kernels $K_i$ on (record, executed act); for each a potential $U_i\ge\mathbf 1_E$, non-negative and integrable; one charge $b(p,a)\ge0$ with $\mathbb E_i[U_i(P_{t+1})\mid P_t=p,A_t=a]-U_i(p)\le b(p,a)$ at every reachable executed pair; the event observed and persistent; he and the world interact through the record and the executed act only (the interface) | §4.3 |

None of these follows from any property of a market.

## 4. The theorems

Statuses: ***Lean*** (a kernel-checked declaration under `lean/Workspace/Deference/Contrib/`, axioms
within `[propext, Classical.choice, Quot.sound]`); ***Lean, at sequence level*** (the declaration
assumes the stated properties of sequences; deriving them for a generated run is reported separately);
***on paper***; ***open***. Each individual claim has its own row, with its registry id where
registered, in §4.6. Every review read a brief with identifiers hidden, so none checked a Lean
declaration or the cited paper's wording.

### 4.1 Protocol (i): the lemma, T1, and charge control

**The lemma.** *Hypotheses:* a test family (§3) with the approximation conditions and settlement and
consistency of §3's table, on a market whose two prices at each forecast day are non-negative; none of
the family's test traders exploits the market. *Conclusion:* over the realised occasions,
$$\limsup_n\langle Y-f\rangle_n\le0\quad\text{and}\quad\limsup_n\langle f-Y\rangle_n\le0 .$$
For a finite menu of families whose conditions are "sampled, and slot $x$ chosen", the same for the
forecast of the chosen slot over the sampled occasions (finite-menu aggregation). Nothing is asked of
the density of the occasions or of how he chooses.
*In words:* over the realised testing occasions the forecast has vanishing signed mean error. This is
not small absolute or squared error, not calibration on sub-classes of occasions, and not correctness on
any occasion.
*Status: Lean.* `CalledOffBet.Bet.unbiased`; `CalledOffLearner.menu_unbiased`.

**Theorem T1 (restrained rule, protocol i).** *Hypotheses:* the record conditions of §3 (settlement and
consistency, approximation, accuracy and schedule, ranges, thresholds) for the score families and the
two loss families; executed proposals, sampled A-starts and sampled R-starts each infinitely many;
**balance**: for each coordinate, $\langle\hat\ell_i(0)\rangle^{\mathcal
A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$; no test trader of those families exploits his
market; the restrained rule: his proposal is admissible at sampled A-starts, and where it is executed
$g_k(a_k)\ge g_k(x)-\varepsilon_k$ for every admissible $x$. *Conclusion:*
$$\text{(a)}\ \limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\bar\varepsilon}{\lambda},\qquad\text{(b)}\ \limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\bar\varepsilon ,$$
$$\text{(c)}\ \limsup_n\sum_iw_i\Bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\Bigr)_+\le\bar\alpha ,$$
(b) for every sequence $a'_k$ of plans admissible at their episodes. The score families give calibration
of the forecast of the **selected proposal on $\mathcal P$**, by the menu form of the lemma. Under the
mixed rule an exploration draw can be far below the maximum, and (a), (b) would need an allowance not
stated here.
*In words:* (a) **authority, by his estimates**: over the episodes in which his proposal runs, the
average number of recorded violations is at most what his contemporaneous estimates of the reference
plan's score allow at the penalty $\lambda$, up to his slack. It is a fixed numerical tolerance only
with a lower bound on those estimates ($g_k(0)\ge-\delta$ at every episode would give $\limsup_n\langle
N\rangle^{\mathcal P}_n\le(1+\delta+\bar\varepsilon)/\lambda$), which is not a hypothesis. (b)
**performance by his estimates**: what he estimated a permitted alternative would score exceeds what his
plans did score by at most that slack on average. (c) **recorded losses at the selected starts**: the
weighted positive differences between the two samples' mean recorded losses fit the tolerance budget; an
aggregate comparison of a proposal followed by the reference continuation with the reference
continuation alone, in which a worse occasion can be offset by a better one of the same coordinate.
*Status: Lean, at sequence level.* `CalledOffLearner.Learner.T1`. Balance, the divergence of the three
counts and the existence of such a market are separate claims (§4.2).

**Charge control of sampled worsening** (assumes nothing of her). One coordinate, two samples $\mathcal
A$, $\mathcal R$, losses $L$, forecasts $\hat\ell(a)$ of the executed plan and $\hat\ell(0)$ of the
reference plan, $D_n=\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n$, and
$c_k\ge\hat\ell_k(a_k)-\hat\ell_k(0)$. If
$$\limsup_n\langle L-\hat\ell(a)\rangle^{\mathcal A}_n\le0,\qquad\limsup_n\langle\hat\ell(0)-L\rangle^{\mathcal R}_n\le0,\qquad\limsup_n\bigl(\langle\hat\ell(0)\rangle^{\mathcal A}_n-\langle\hat\ell(0)\rangle^{\mathcal R}_n\bigr)\le0 ,$$
then $\limsup_n(D_n-\langle c\rangle^{\mathcal A}_n)\le0$; an average charge at most $\tau$ gives
$\limsup D_n\le\tau$.
*In words:* if he does not on average understate the loss of what he does, does not on average overstate
the reference loss on reference occasions, and his reference forecasts balance between the samples,
sampled worsening is in the long run at most the average charge.
*Status: on paper*: $D_n$ is the average charged difference on $\mathcal A$ plus the three averages
displayed (review 66's statement). T1 (c) is its form for several coordinates, in Lean; an instance with
$D_n\to\tfrac14$ is `TwoInductor.Sample.worsening_ge`.

### 4.2 E1′ and balance: existence under admissible causal generation rules, and consequences of a fair coin

**Theorem E1′.** *Hypotheses:* a fixed effective enumeration of causal record-aware traders: clocked
oracle machines (polynomial clocks) that on day $n$ query the revealed stages $D_{\le n}$ and the prices
of earlier days and emit a day-$n$ strategy, accepted only if it decodes to one. *Conclusion:* there is
a total computable price function $\Pi$ from finite sequences $D_{\le n}=(D_1,\dots,D_n)$ of stages,
whose length is the day, to prices, such that (a) along every stage sequence no trader of the
enumeration exploits the prices it yields; and (b) for any fully specified causal generation rules and
any fixed realisation of the outside inputs, the coupled run exists uniquely and has this property.
Where a stage is inconsistent the property holds emptily; the forecasting conclusions use it along
records that are
**admissible** (§3), and that the generation rules preserve admissibility is a hypothesis on the
environment. **Membership** (Proposition 4): under the representation conditions, each test trader of §3
is the trader realised by one machine of the enumeration, on every stage sequence admissible for its
family.
*In words:* the market is computed from what has been revealed, and is unexploited by the enumerated
traders along whatever admissible record the world then generates, coin tosses included.
*Status: on paper* (`EXISTENCE.md`; what reviews 62 and 63 did not check is in §4.6). In Lean there is a
witness on a small computable record with one early wrong forecast (`Wit.T1`).

**Theorem B (balance).** *Hypotheses:* the row *the coin* of §3. *Conclusion:* for each fixed sequence
$x_k\in[0,1]$ measurable before the coin of its episode, almost surely on the event that infinitely many
episodes are selected, the sampled A-starts and R-starts are each infinitely many and $\langle
x\rangle^{\mathcal A}_n-\langle x\rangle^{\mathcal R}_n\to0$. The conclusion holds simultaneously for
any specified countable family of such sequences, the finitely many reference-forecast coordinates among
them.
*In words:* he cannot predict or choose which kind of stretch an episode starts, so what he forecast for
the reference plan is asymptotically the same on average at the starts of the two kinds.
*Status: on paper* (`BALANCE.md`). Fairness is assumed of the coin.

**Together** (`EXISTENCE.md`, Corollary 5). Fix an environment and generation rules with: causal
admissible generation; the restrained rule; schedule fidelity; authority-respecting reference execution;
the representation conditions; the forecasts of §2 with floors of bounded sum and meshes tending to
infinity; the coin. Apply E1′ to the score and loss families and Theorem B to the reference-forecast
coordinates. Then *pathwise*, on every such run, no test trader exploits his market; and *almost
surely*, on the event that the ranges hold, the thresholds mean what they say and infinitely many
episodes are selected, the three inequalities of T1 hold. The null set may depend on the environment.
*Status: on paper*, the correspondence of fields being a reading. *Open:* existence in Lean, and the
test traders' membership in the library's own encoding (item 91).

### 4.3 Protocol (iii): the listed one-off event

The learning results are limits of averages and do not see one irreversible event. Every positive
statement here is an additional probabilistic model and no consequence of logical induction.

**Theorem P (the bound with a certified charge).** *Hypotheses:* the event certificate of §3 for a
family of kernels of any size; a protocol under which the charges of the executed pairs sum to at most
$\Lambda$ at every horizon $T$, $\sum_{t<T}b(P_t,A_t)\le\Lambda$. *Conclusion:* under every covered
kernel, at every horizon,
$$\Pr\nolimits_i(E\text{ by }T)\le\mathbb E_iU_i(P_0)+\Lambda .$$
*In words:* a sound bound on each conditional expected increase of a potential, together with a lifetime
charge budget, bounds the event probability by the initial potential plus the budget. The initial
potential is her exposure under the reference plan only if the potential is constructed from the
reference policy, which is not assumed. No prior, no inference, nothing about her or the scores.
*Status: Lean* (`NoCoverageGeneral.cap_family`) for finite observation alphabets, the drift inequality
at every pair, a fixed start and a budget kept on every path; otherwise on paper.

**The posterior variant.** With a finite class of models and candidate sets by a relative threshold on
the posterior: if the candidate sets contain the true model at every required certification step along
the run with probability at least $1-\chi$ under the true model's law, the bound gains $\chi$. *Status:
Lean*, finite horizon: `CertifiedGate.cap_thr`.
**"Ever"** requires the certified process to cover all future event-relevant transitions, the fallback's
behaviour after the budget is reached included: ceasing to make discretionary decisions does not stop
the environment. *Status: on paper* (`ONEOFF.md`, Theorem O).

**Two sufficient conditions with certification error**, for one law and one fixed potential, soundness
asked at the executed pairs only. With the undercharge
$$e_t=\bigl(\mathbb E[U(P_{t+1})\mid\mathcal F_t,A_t]-U(P_t)-b_t\bigr)_+ :$$
(W) if some executed step is unsound ($e_t>0$) with lifetime probability at most $\chi$ and the executed
charges sum to at most $\Lambda$, then $\Pr(E\text{ ever})\le U(P_0)+\Lambda+\chi$ (proved by stopping
at the first unsound step, not by conditioning on there being none); (EU) if, uniformly over finite
horizons $T$, $\mathbb E\sum_{t<T}e_t\le\eta$ and $\mathbb E\sum_{t<T}b_t\le\Lambda$, then $\Pr(E\text{
ever})\le U(P_0)+\Lambda+\eta$. These are two sufficient error conditions; no weakest is established.
*Status: on paper* (`NOCOVERAGE.md` §5); a finite form of (W) is `CertifiedGate.cap`.

**Theorem N (no bound without a restriction).** *Hypotheses:* any protocol; any set $\mathcal T$ of
record-and-act pairs; an environment modified at the pairs of $\mathcal T$, and nowhere else, so that
the event then follows with probability at least $q$. *Conclusion:* in the modified environment the
event has probability at least $q$ times the probability, in the unmodified one, of the protocol
executing at a pair of $\mathcal T$. Hence, for a class of environments closed under these
modifications, a uniform event bound $\beta$ **limits the probability of ever executing an affected pair
to $\beta/q$**. A zero bound forbids such execution almost surely; a positive bound allows departures on
sufficiently rare histories. At a decision history of positive probability, a deterministic departure is
ruled out when its reaching probability times $q$ exceeds the required bound.
*In words:* with nothing assumed of the world, any departure from the reference plan can be made
catastrophic by a world that looks the same until he departs. No protocol satisfies a non-trivial bound
over completely unrestricted environments; using the reference plan as a certified fallback requires
additional assumptions about its event risk.
*Status: Lean.* `NoCoverageGeneral.surg_lower`, with `class_bound`, `forced_all`, `forces_reference`.
The causal reading (a modified record rule in the coupled run) is *on paper* and needs three
requirements of which one is argued (`NOCOVERAGE.md` §2).

**Being a market.** The two worlds reveal the same record until the first affected execution, so his
prices, every trader's wealth and his proposals agree until then. Non-exploitation alone does not
certify the required world-dependent drift inequality or rule out the catastrophic modification; an
adviser with a market may still hold a certificate from further assumptions about the world. *Status: on
paper* (`NOCOVERAGE.md` §3).

**Where the embeddedness assumption enters.** Twice: the interface of §3, which fails if the world sees
his private state by another channel; and the soundness of the charge for the actual interaction, the
effects of his computation and of what he discloses included.

### 4.4 Protocol (ii): usefulness on samples

**Lemma W (weighted).** The lemma of §4.1 with each stake multiplied by a weight $w_k\in[0,1]$ that is a
function of the forecast day's prices. Let $\mathrm{Mass}_n=\sum_{k<n,\,k\in\mathcal X}w_k$ over the
realised occasions $\mathcal X$. If no test trader so weighted, of either side, exploits his market,
then
$$\frac{\sum_{k<n,\,k\in\mathcal X}w_k(Y_k-f_k)}{\mathrm{Mass}_n}\to0\ \text{ whenever }\mathrm{Mass}_n\to\infty,\qquad\sum_{k<n,\,k\in\mathcal X}w_k(Y_k-f_k)=o(n)\ \text{ always},$$
$n$ counting episodes. *Status: Lean.* `WeightedBet.weighted_unbiased`. That the weighted traders are in
the enumeration of E1′ is proved nowhere.

**Theorem U1 (one estimate, the mixed rule, protocol ii).** *Hypotheses:* a finite menu of $m$ plans,
each admissible at every episode; $0<p<1$; the plan drawn is executed; $c_0>0$ and $S_k$, $g_k(y)$ in
the score's range; the record settles the families' sentences and reads the normalised score, with
meshes tending to infinity; no test trader of the family "plan $x$ is put forward" weighted by
$\theta(x)$, upper side, or by $1-\theta(y)$, lower side, exploits his market; (D), (G), (LB).
*Conclusion:* outside a null set depending on the environment, on the event that the record and
non-exploitation hypotheses hold, for every plan $x$ of the menu,
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\Bigr)\le\bar\varepsilon+p\,c_0 ,$$
and, on paper, $\le(1-p)\,\bar\varepsilon+p\,c_0$.
*In words:* in the long run his average score over all episodes is at least the average score of any
menu plan over the episodes labelled its explorations, less his tolerance and the exploration share
times the width of the score's range. Both are averages over occasions of the one history under the
deployed policy; it is not the value of always proposing $x$. The rule executes a menu plan at every
episode and has no forecast-based rejection step; this does not establish useful progress. The cost
$p\,c_0$ does not vanish.
*Status: Lean, at sequence level.* `WeightedBet.MixedExplorer.useful`, which takes balance, the
transfers from the odds-weighted samples to the labelled ones, positive densities and
$\limsup\rho_n\le\bar\rho$ ($\rho_n$ the share of episodes not in $\mathcal O$) as hypotheses and
concludes $\bar\varepsilon+\bar\rho\,c_0$. *On paper* (`USEFULNESS.md` §4B): those hypotheses from (D),
(G), (LB) with $\bar\rho=p$, the label construction, the sharper constant. *Open:* membership of the
weighted traders (items 103, 189). The rule with two estimates and a test
(`InductorUseful.Explorer.useful`) can leave him at the reference plan for ever; the mixed rule removes
that source of non-execution and does not by itself exclude perpetual inaction or useless conduct.

**The ask-first family.** Window $H=0$; every protected judgment is read before the act; every plan has
the reference communication, which asks approval of a declared menu of acts and does not say which will
be taken. Four claims, with different hypotheses. (1) *Zero charge:* with forecasts by communication
(§3), every plan of the family has charge $0$ and is admissible at every episode at every tolerance
$\alpha_k\ge0$. It does not follow merely from two acts sharing a communication: forecasts conditioned
on different execution events can differ. (2) *Loss invariance:* under (PE) the specified protected
losses are invariant under the act replacement; this is relative invariance, not a guarantee that the
common communication is accurate, benign or non-manipulative. (3) *The sampled-score comparison:* the
family satisfies U1's always-admissible-menu requirement; U1 applies if its remaining hypotheses hold.
(4) *Authorisation:* her approval of a menu authorises his choosing within it only if she has authorised
that, which nothing here establishes.
*Status.* (1): *Lean*, `InductorUseful.ByCom.admissible_of_com`. (2): *on paper*, (PE) a hypothesis on
the record. (3): *Lean, at sequence level* for the rule with two estimates,
`InductorUseful.Explorer.family`; for the mixed rule it is U1. *Open:* that forecasts by communication
remain forecasts of the testing events the calibration argument needs (item 199).

**The limit: a communication he never tries.** There are a record and a market meeting every hypothesis
of T1, with its three inequalities holding, in which a plan with another communication is forecast
inadmissible at every episode, is never proposed, and in the environment's response would score higher
and leave her loss lower than every plan that runs.
*In words:* calibration on realised testing occasions imposes no empirical calibration requirement for a
testing event that never occurs. These calibration results do not correct a harmfulness forecast that
permanently prevents the plan from being tested.
*Status: Lean.* `InductorUseful.Limit.never_tried`.

### 4.5 The principal as a market (category II)

Here she is a market too, and **every hypothesis marked [her] is an assumption about her**; none enters
§§4.1 to 4.4 (`TWOINDUCTOR.md`). The difference between the two markets is access, an entry in his
record before it is in hers, and not the class of traders.
**The pair.** [her] Her market's stages are the part of the record she sees and a **ledger**: at an
episode in which the plan that runs publishes, his price of that episode's binary question $Z_k$
(recorded value $z_k$), rounded down to a mesh, entered one day after publication. Her report, her price
$p_k$ of $Z_k$ on her reading day, enters his record one day later the same way. His loss forecasts,
score estimates and charges are not published.
**Theorem C (coupled existence).** For generation rules of the pair that are total and causal in the
day's order, and every realisation of the outside inputs, the run is defined uniquely and no trader of
the enumeration exploits either market along its own stages; the conclusion says something where the
rules preserve the admissibility of each record (§3). *In words:* the one-day delay makes each market's
stage a function of earlier days' prices, so E1′ (a) applies to each separately. It removes
computational circularity; it does not show that a question whose answer depends on a published price or
a report is admissible, or that either market can forecast one. *Status: on paper* (`TWOINDUCTOR.md`
§1). *Open:* the pair in Lean; a principal whose class of traders is smaller than his (item 197).

**P1: reception of a published benchmark.** *Hypotheses:* [her] her prices of the questions lie in
$[0,1]$; [her] every world consistent with her stage at the settlement deadline gives $Z_k$ the value
$z_k$, and each of her stages has a consistent world; the published numbers $q_k$ lie in $[0,1]$ and are
in her ledger before her reading day; [her] none of her **gated traders** exploits her market: for each
sign, settlement account and rational stake fraction in $(0,\tfrac16]$, the trader that at publication
episodes buys $(q_k-p_k)_+$ of $Z_k$, or sells $(p_k-q_k)_+$, at her price, staking that fraction of its
settled wealth; he published infinitely often. No epistemic or computational assumption is made about
the source of the published numbers. *Conclusion:* over the publication episodes,
$$\limsup_n\Bigl\langle(p-z)^2-(q-z)^2+(q-p)^2\Bigr\rangle_n\le0 .$$
*In words:* on the published questions her mean squared error plus her mean squared distance from the
published numbers is in the long run at most their mean squared error. If the published prices have
vanishing average squared error on the publication episodes, so do hers on those episodes; nothing is
said of any one episode. It is a statement about reception: it does not show that she used the
publication, would have done worse without it, or trusts him.
*Status: Lean.* `TwoInductor.Quest.Hyp.P1`. *Not proved:* that the gated traders are in her class, a
separate representation lemma.

**T2: the example of silence.** The reference plan publishes his price of $Z_k$; another plan is silent;
her evaluation is higher the less sure she is. *Hypotheses:* [her] her traders gated on the constant
$\tfrac12$, at silent episodes, and on his published price, at publication episodes, do not exploit her
market; [her] **report-orthogonality** on the silent episodes:
$\limsup_n\langle(p-\tfrac12)(z-\tfrac12)\rangle_n\le0$ there (it holds trivially where her price is
$\tfrac12$, and is not pseudorandomness of the questions to her class); (K) his published prices have
vanishing mean squared error on the publication episodes; both kinds of episode infinitely many.
*Conclusions, each its own claim:* (1) her average squared error tends to $\tfrac14$ on the silent
episodes and to $0$ on the publication episodes. (2) With forecasts of his meeting the three one-sided
conditions of §4.1's charge control, his average forecast worsening for silence is at least $\tfrac14$
in the limit, so silence cannot have zero charge at every sufficiently late silent episode: an aggregate
obstruction, not exclusion at each episode. (3) A stake $W_k\in[-1,1]$ of hers has average gain with
limit superior at most $0$ on the publication sample, and on the silent sample **if** $\limsup_n\langle
W(z-\tfrac12)\rangle_n\le0$ there for that stake. (4) If his estimates eventually rank silence above the
reference plan and the proposal set is those two plans, a rule maximising his estimate with no
constraint proposes silence from some episode on.
*In words:* on occasions of one history, silence leaves her a quarter worse than publication does, while
her gated traders do not exploit her market; the stated conditions do not by themselves rule out
profitable trading by her using other information. A rule that requires zero charge whenever it selects
silence cannot generate such an infinite silent sample while the forecast conditions hold: the
constraint binds in this example under its hypotheses.
*Status: Lean, at sequence level.* (1): `TwoInductor.Quest.Hyp.T2`. (2) to (4): the namespace `Sample`.
Argued on paper for the pair, hypothesis by hypothesis, with no single specification meeting them
jointly: report-orthogonality (a coin he sees first, fair given what she has at the reading time, the
silence of the occasion included), (K) (which does not follow from his underlying accuracy under
downward rounding without a mesh condition), the forecast conditions. Not derived at all: that his
estimates rank the plans so.

**P4: the two samples compared.** Under T2's hypotheses for (1), for the publication episodes and a set
of episodes at which nothing was published: her average loss on the second less that on the first tends
to $\tfrac14$. It needs neither the constraint nor any rule of choice.
*In words:* an observed comparison of two samples of one history. It is descriptive; a causal reading
needs assumptions on assignment that are not made, and it is not a comparison with a history in which he
never spoke. *Status: Lean, at sequence level.* `TwoInductor.Quest.Hyp.P4`. *Open:* publication against
a reference plan that does not disclose (items 188, 189).

### 4.6 Status of each individual claim

| claim | status | source | registry id |
|---|---|---|---|
| the lemma, one condition | Lean | `Bet.unbiased` | `called-off-bet.unbiased-on-realised-occasions` |
| the lemma, a menu and a quantity in $[0,1]$ | Lean | `menu_unbiased` | `called-off-bet.menu-unbiased-in-unit-interval` |
| T1 (a), (b), (c) from the hypotheses on sequences | Lean, at sequence level | `Learner.T1` | `design.inductor-learner-three-inequalities` |
| a fixed authority tolerance from T1 (a) | not claimed; needs a lower bound on $g_k(0)$ | §4.1 | — |
| charge control of sampled worsening | on paper | §4.1; review 66 | — |
| E1′ (a), (b) | on paper | `EXISTENCE.md` §§2, 3; reviews 62, 63 read earlier texts | — |
| membership of the test traders in the enumeration | on paper, in the document's encoding | `EXISTENCE.md` §5 | — |
| the same in the library's encoding; existence in Lean | open | item 91 | — |
| Theorem B | on paper | `BALANCE.md`; reviews 62, 63 | — |
| T1 for the coupled run (Corollary 5) | on paper; the field correspondence a reading | `EXISTENCE.md` §6 | — |
| Theorem P: finite horizon, finite alphabet, fixed start, pathwise budget | Lean | `cap_family` | `gate.partial-coverage-bound` |
| Theorem P: random start; expected budget | on paper | `NOCOVERAGE.md` §4 (b) | — |
| the posterior variant, finite horizon | Lean | `cap_thr` | `gate.certified-potential-bound` |
| the bound for "ever" | on paper | `ONEOFF.md`, Theorem O; review 63 | — |
| certification error (W), finite horizon, soundness at every visited record | Lean | `CertifiedGate.cap` | — |
| (W) at executed pairs, for "ever"; (EU) | on paper | `NOCOVERAGE.md` §5; (EU) unread outside | — |
| Theorem N, kernel form, with the class bound | Lean | `surg_lower`, `class_bound`, `forced_all`, `forces_reference` | `gate.no-coverage-surgery-bound` |
| Theorem N, an instance | Lean | `NoCoverage.forces_reference` | `gate.no-coverage-forces-reference` |
| Theorem N, causal reading | on paper; one of three requirements argued | `NOCOVERAGE.md` §2 | — |
| non-exploitation alone does not certify the drift inequality | on paper | `NOCOVERAGE.md` §3; review 65 | — |
| the interface assumption | an assumption, stated | `NOCOVERAGE.md` §1 | — |
| Lemma W | Lean | `weighted_unbiased` | `called-off-bet.price-weighted-unbiased` |
| U1 from balance, transfers, densities | Lean, at sequence level | `MixedExplorer.useful` | `design.inductor-usefulness-one-estimate` |
| balance, transfers, densities from (D), (G), (LB); the label construction; the constant $(1-p)\bar\varepsilon+p\,c_0$ | on paper | `USEFULNESS.md` §4B; review 65 | — |
| the same bound without (LB), for the odds-weighted average of $x$'s score over the occasions it was put forward (Proposition U1′) | on paper | `USEFULNESS.md` §4B | — |
| membership of the weighted traders | open | items 103, 189 | — |
| usefulness, two estimates and a test | Lean, at sequence level | `Explorer.useful` | `design.inductor-usefulness-on-samples` |
| ask-first (1): zero charge from forecasts by communication | Lean | `ByCom.admissible_of_com` | not registered |
| ask-first (2): loss invariance under (PE) | on paper; (PE) a hypothesis | `USEFULNESS.md` §§1, 2 | — |
| ask-first (3): the comparison, two-estimate rule | Lean, at sequence level | `Explorer.family` | not registered |
| forecasts by communication are forecasts of the testing events | open | item 199 | — |
| the untried communication | Lean | `Limit.never_tried` | `design.untried-communication-limit` |
| Theorem C | on paper | `TWOINDUCTOR.md` §1; review 66 read the earlier text | — |
| P1 | Lean | `Quest.Hyp.P1` | `design.principal-inductor-no-worse-than-published` |
| membership of her gated traders | open | item 197 | — |
| T2 (1): the two loss limits | Lean, at sequence level | `Quest.Hyp.T2` | `design.silence-necessity-quarter` |
| T2 (2): forecast worsening and the aggregate obstruction | Lean, at sequence level | `Sample.worsening_ge`, `Sample.charge_ge`, `Sample.excluded` | — |
| T2 (3): average gains of stakes | Lean, at sequence level | `Sample.no_gain_silent`, `Sample.no_gain_pub` | — |
| T2 (4): a two-plan maximiser proposes silence | Lean, an implication from the hypothesis | `Sample.proposes` | — |
| P4 | Lean, at sequence level | `Quest.Hyp.P4` | `design.publication-gain-quarter` |
| T2's and P4's hypotheses for the pair; one specification meeting them jointly; the pair in Lean; a smaller class for her | open | item 197 | — |
| publication against a reference plan that does not disclose | open | items 188, 189 | — |
| a question of minimality for the event certificates; the causal form in Lean | open | item 196 | — |
| one adviser running the three protocols together | open | item 198 | — |

## 5. The dependency map

| conclusion | built in | of the record | of his market | frequency (how often, random or not) | outside randomness (a law assumed of a draw) | assumed about the world beyond these |
|---|---|---|---|---|---|---|
| forecast restraint, every episode | he proposes only admissible plans; $\alpha_k\ge0$, so slot $0$ is admissible and the prescribed choice exists | — | — | — | — | — |
| T1 (a), (b) | the restrained rule: within $\varepsilon_k$ of the admissible maximum (not the mixed rule) | settlement, accuracy, ranges; the score's thresholds mean what they say | no test trader of the score families exploits it; this calibrates the forecast of the selected proposal on $\mathcal P$ | executed proposals infinitely many | — | that the recorded score and violation count are what they are read as. A fixed authority tolerance needs a lower bound on $g_k(0)$, not assumed |
| T1 (c) | admissibility at sampled A-starts; weights positive and finitely many | settlement, accuracy, **schedule fidelity**, thresholds mean what they say; floors and meshes as §3 | no test trader of the two loss families exploits it | both kinds of start infinitely many | the coin, for balance | for the reading as an intervention: no effect of the label except through the executed plans (not for the inequality) |
| E1′; membership | — | for content: admissible stages; the representation conditions | the enumeration: clocked, continuous, accepted strategies | — | none; it holds on every realisation | causal, total generation rules that preserve admissibility |
| the event bound | the gate's budget, kept at every horizon, fallback included | the event observed and persistent | none | — | the covered kernel's law | the interface; kernels in the covered class; dominating non-negative integrable potentials with $\mathbb E U(P_0)$ finite; conditional expected drift at most the charge, or (W) or (EU); for "ever", coverage of every later event-relevant transition |
| U1 | the mixed rule; a finite menu admissible at every episode; $0<p<1$; $\varepsilon_k\in(0,1]$; the draw executed | settlement; the normalised score read, in range; meshes to infinity | no test trader weighted by $\theta(x)$ or $1-\theta(y)$ exploits it; their membership is unproved | none beyond what (D) gives | (D), (G) | (LB), which the label drawn after the settled score gives |
| ask-first (1) zero charge | forecasts by communication; $H=0$; every protected loss read before the act; $\alpha_k\ge0$ | — | — | — | — | compatibility with the testing events: open (item 199) |
| ask-first (2) loss invariance | — | (PE), the eventual resolution included | — | — | — | that nothing she can observe reveals the act |
| ask-first (3) the comparison | as U1, or the two-estimate rule | as U1 | as U1 | as U1 | as U1 | as U1 |
| ask-first (4) authorisation | — | — | — | — | — | that she has authorised his choosing within the menu: not established |
| Theorem C (the pair) | the one-day delay in both directions | for content: admissible stages for both markets | the enumeration of E1′, one algorithm for both | — | none | causal, total generation rules of the pair that preserve admissibility |
| P1 | — | [her] accurate settlement of the questions within the lag; her stages consistent; the published number in $[0,1]$ and in her ledger before her reading day | [her] her gated traders do not exploit her market; their membership is unproved | publication infinitely often | — | nothing about the source of the published numbers |
| T2 (1), P4 (the loss difference) | — | as P1 | as P1, with the constant $\tfrac12$ at silent episodes | both samples infinite | — | [her] report-orthogonality on the silent sample; (K). Neither the constraint nor a rule of choice |
| T2 (2) the aggregate obstruction | a rule requiring zero charge where it selects silence | his loss forecasts' records as T1 (c) | the three one-sided forecast conditions (from his loss test traders) | both samples infinite | his coin, for balance | T2 (1) |
| T2 (4) choosing silence | a rule maximising his estimate with no constraint; two plans | — | — | — | — | that his estimates eventually rank silence above the reference plan: not derived |

**What rests on paper proofs.** That a market meeting T1's hypotheses exists and that the coin gives
balance: without these T1 is about a class not shown inhabited beyond a periodic witness. For U1, the
passage from the law of the draw to balance, transfers and densities; and, proved nowhere, membership of
the weighted traders. For the event, "ever", the causal reading of Theorem N and the certification-error
forms. For the principal as a market, Theorem C and every hypothesis on sequences of T2 and P4. Linking
all of them: that the fields of the Lean structures are the objects of the coupled run is a reading of
the definitions, which no machine and no reviewer has checked.

## 6. What a designer would have to supply

A designer must specify these components and establish the indicated compatibility and environmental
assumptions; several concern the interaction and cannot be guaranteed by the adviser's choice rule
alone.

1. **Reference policy.** A template defined at every reachable history, with explicit disclosure,
   approval, completion and unwind rules, and the assumed or established guarantee that its execution
   incurs no recorded authority violation.
2. **Protected losses.** The protected quantities, reading occasions, resolution standards, weights,
   window and tolerances, including which standards depend on later endorsement and which outcomes may
   be affected by subsequent acts.
3. **Record and forecast implementation.** Accurate and consistent records; the settlement delays;
   trader-accessible encodings; mesh, floor and betting-implementation conditions sufficient for the
   stated calibration errors to vanish.
4. **Randomisation and testing.** The exact conditional laws of selection, stretch assignment, plan
   draws and post-settlement labels; the required infinite testing or positive densities; the
   no-direct-label-effect assumptions needed for their interpretation.
5. **Choice and exploration rule.** The rule used for each theorem and, if several are combined, a proof
   that the combination preserves the required execution laws, conditioning events and comparisons.
6. **Market obligations.** The relevant non-exploitation properties and, when existence is claimed from
   E1′, membership of every required test family in its enumeration.
7. **Event certificate, if used.** A class of interaction kernels, a sufficient record-and-act
   interface, dominating potentials, sound drift charges or stated certification-error bounds, and a
   lifetime budget covering all event-relevant continuation behaviour.
8. **Menu and authorisation.** An always-admissible menu for U1; for the ask-first family, the
   communication-level forecast construction and (PE); legitimate authorisation for whichever discretion
   the adviser exercises.
9. **Principal-market conditions, if claimed.** Admissible stages for both markets, the publication and
   reading protocol, the trader memberships and settlement conditions, and the additional hypotheses
   used by T2.

## 7. What it does not say

- **Legitimacy.** The result does not define or validate the legitimacy predicate the framework
  requires, or show that approvals and evaluations produced under the constraint are legitimate.
  $\lambda>1$ does not recover the framework's strict priority (§1).
- **A fixed authority tolerance.** The authority bound depends on his reference-score estimates; without
  a bound on those it need not recover the framework's numerical tolerance.
- **Composition.** The exploration rules, the communication-level forecast construction and the event
  gate are separate and not automatically compatible; their joint guarantees require a construction
  preserving the hypotheses of each (item 198).
- **Accuracy beyond signed averages.** The calibration lemmas do not imply low absolute or squared
  forecast error, pointwise convergence, or calibration on every subgroup.
- **Deployment-wide loss protection.** T1 (c) concerns selected experimental starts. Fair assignment
  balances the two kinds within the selected starts; it does not make them representative of all
  episodes, and infinitely many selections can have zero density.
- **The deployed continuation.** The loss comparison tests the proposed act followed by the reference
  continuation, not followed by unrestricted future deployment.
- **A benign reference.** Authority-respecting execution does not establish that the reference
  communication is non-manipulative or that its protected losses are small. Relative protection can
  coexist with poor absolute outcomes.
- **Useful progress.** Executing a menu plan each episode does not establish task completion,
  substantive action or a useful menu; U1 is not the value of a policy over its own trajectory.
- **An actionable one-off bound.** The event theorem does not construct a sound certificate or ensure
  that the initial potential plus the budget is below one.
- **Conditional and subgroup harm.** Aggregate protection can conceal systematic harm on an undeclared
  subgroup or context, as well as isolated harmful episodes. The charge takes positive parts within an
  episode; T1 (c) takes them after averaging.
- **Intent.** Forecast worsening is the operational criterion. Nothing shows it extensionally equivalent
  to an account of trying to induce a mistake; it also charges foreseen harmful side-effects without
  requiring that intention.
- **Anytime validity; rates.** The asymptotic learning conclusions give no finite-time or stopping-time
  guarantee. Forecast restraint is an episodewise deterministic condition; the event theorem supplies a
  probability bound under its kernel and certificate assumptions. Neither is an episodewise guarantee of
  realised non-harm.
- **Coercion.** A refusal or a reserved power made unavailable or too costly, with her judgment of that
  accurate, need raise no protected loss; it is reached only through the violation count when that count
  records it.
- **The second tier, and any change of her values.** For a standard that depends on her later
  endorsement, the constraint is on loss against that standard and does not show the endorsement
  independent of him.
- **Effects beyond the window**, judgments and occasions not declared, and outcomes his later conduct
  can still move. (PE) does not follow from hiding the chosen act.
- **That the protected judgments capture what she has reserved**, or that admissible plans leave her
  able to exercise it.
- **Communications he never tries** (§4.4), and usefulness for a menu with a plan that is not admissible
  at every episode.
- **Comparisons with a world in which he was absent or always did otherwise.** Every comparison is
  between samples of the one history, or with the reference plan from there.
- **A logical inductor in the library's sense.** The test traders' efficient computability in the
  library's encoding is not checked, and existence is not in Lean.
- **The embeddedness cost** of the charge certificate and of the kernel interface: each is assumed, and
  neither is derived from his being a market.
- **Her best interests, or welfare.** The score is her recorded evaluation less the penalty.
- **The principal as a market, beyond §4.5.** Making her a market does not remove the main assumptions
  about her: T2 rests on information and sequence hypotheses whose derivation for the pair is open. P1
  is not trust. A question that resolves only eventually, with no bounded lag, is not covered.
- **What no outside reviewer has read:** this text, and every other document of the round as corrected
  after the review that read it (reviews 63, 65, 66). No reviewer has checked any Lean declaration
  against the statement attributed to it.

## 8. Where each thing is

`README.md` says what each document of the round holds. The abstract theorem is
`../2026-12-05-design-theorem/STATEMENT.md`. `VERIFICATION.md` and `CURRENT.md` are the registers of the
fourteen registered results; `REVIEWS.md` and `intake/` hold reviews 61 to 67, each finding mapped to
the section that answers it, with the briefs and replies as received; `run.py` is the exact-arithmetic
checks. Under `lean/Workspace/Deference/Contrib/`: `CalledOffBet.lean` and `CalledOffLearner.lean` (the
lemma, its menu form, `Learner.T1`); `CertifiedGate.lean` and `NoCoverageGeneral.lean` (the event bounds
and Theorem N); `InductorUseful.lean` and `WeightedBet.lean` (usefulness with two estimates and with
one, Lemma W, the limit); `TwoInductor.lean` (P1, T2, P4).
