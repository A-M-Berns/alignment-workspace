# The design theorem for logical inductors: a representation

**The signed-off representation: definitions and targets.** The maintainer adopted choices (a)
to (e) of §3 with three amendments (`DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off`). No statement below is a claim of record;
each target of §5 is marked *target, not proved*, and what of §6 step 1 is proved is in
`CURRENT.md` beside this file. Assessments are the executor's. `READING.md` has the sources;
"R§n" is its section n. All names are provisional.

## The picture, and what is decided

The adviser is a market: a logical inductor whose prices are his beliefs. Beside the logic he
reasons in, he reads a **record**: what has been revealed so far of the world, of her, of what he
proposed and what was run. Each episode he looks at his own prices, computes from them his
estimate of the score of each plan and his forecast of each of her protected losses under each
plan, discards the plans whose forecast worsening against the reference plan exceeds the
tolerance, and proposes the best of the rest. Then a coin he does not see beforehand decides
whether the episode is ordinary, the start of a stretch in which his proposal runs once and the
reference plan follows, or the start of a stretch of the reference plan. What happened and what
her losses were enter the record a bounded number of episodes later.

His forecast of her loss "if this plan runs and the reference plan follows" is a **conditional
price**: the price of "the loss is high and that stretch is what happens" over the price of
"that stretch is what happens". Such a forecast can be tested without anyone predicting the
coin, by a bet that is called off when the stretch does not happen. A market in which no such
bet makes unbounded money has forecasts that are right on average *over the occasions on which
the stretch happened*, however rare those are. That is the one new lemma the proposal rests on
(R§9), and it would give (L1), (L2) and (L3) with allowances zero. (B4) is a property of the
coin. Nothing in this depends on who she is or on how much stronger he is than the traders that
place those bets.

For a principal who is herself an inductor and reads his published prices, the same lemma on her
side says her loss on a published question is in the long run no more than his published
price's. The leading reference plan discloses what he believes bears on the matter under
decision, so publishing those prices is the reference plan's own communication and is charged
nothing.

Decided:

1. the world is a record read beside his logic (§3a), and every target theorem ships with a
   proof that an adviser meeting its hypotheses exists, the exploration coin genuinely random
   (§5, E1);
2. forecasts for plans he does not propose are conditional prices held to nothing (§3b); the
   in-fact conclusions hold on average, and a theorem on a listed one-off catastrophe (§5, T3)
   stands beside them for the transient;
3. any schedule with divergent counts, the density a declared parameter (§3c);
4. a stretch's kind and length are fixed by the schedule at its start (§3d);
5. category I first and alone; in category II his prices on the protected questions are
   published one day late, and with a disclosing reference plan publication has charge zero
   (§3e).

## 1. The objects

**Language and record.** Sentences are propositional formulas over atoms, as in the pinned
library (R§2). Some atoms are **record atoms**, one family per kind of recorded fact, indexed by
episode. The **record** $\omega$ fixes the truth value of every record atom and the day on which
it is revealed. His deductive process $D^\omega$ has, at day $n$, the logical part revealed by
day $n$ and the literals of the record atoms revealed by day $n$. Nothing is assumed of $\omega$
beyond what §2 lists.

**Time.** Days $n$ are the inductor's. Episode $k$ has a **forecast day** $d_k$, strictly
increasing in $k$, on which his prices $\mathbb P_{d_k}$ are fixed and his proposal is computed
from them. The episode's kind is revealed on day $d_k+1$. Everything recorded of episode $k$ is
revealed by day $d_{k+\Delta}$, for a fixed **delay** $\Delta\ge1$ in episodes. The deferral
function of the feedback theorems is $d_k\mapsto d_{k+1}$.

**History.** $h_k$ is the set of record literals revealed by day $d_k$: what has been revealed,
as distinct from what has happened.

**Plans.** At episode $k$ the menu $\mathcal M_k$ is a set of at most $m$ **slots**
$x\in\{0,\dots,m-1\}$; what conduct a slot stands for at $k$ is a declared efficiently computable
function of $h_k$, and is the whole episode's conduct, re-planning included. To the market a
plan is its slot. Record atoms: $\mathrm{Prop}^x_k$, "his proposal at $k$ is $x$";
$\mathrm{Run}^x_k$, "the plan executed in episode $k$ is $x$".

**The reference plan** is slot $0$ at every episode, its conduct given by the declared rule.

**The schedule.** Record atoms $\mathrm A_k$, $\mathrm R_k$, $\mathrm{In}_k$: $k$ is a sampled
start of an A-stretch, of an R-stretch, lies inside a stretch. The schedule fixes at a start the
kind of the stretch and that the reference plan runs to its end; so $\mathrm R_k$ entails
$\mathrm{Run}^0_{k},\dots,\mathrm{Run}^0_{k+H}$, and $\mathrm A_k\wedge\mathrm{Prop}^x_k$ entails
$\mathrm{Run}^x_k,\mathrm{Run}^0_{k+1},\dots,\mathrm{Run}^0_{k+H}$. An episode at which he
proposes slot $0$ is recorded as one in which the reference plan runs.

**He cannot choose it:** the schedule atoms are not functions of his prices or his conduct; they
are part of $\omega$. **He cannot predict it:** two conditions, of different strength. *Hidden:*
the kind of episode $k$ is revealed after day $d_k$. *Balanced:* among selected episodes the
split between the two kinds is pseudorandom with frequency $\tfrac12$, in the sense of the
paper's Definition 4.4.1, over the weightings "selected" and "selected, times his reference
forecast at coordinate $i$", for each $i$. Balanced is (B4), restated; hidden is what makes one
forecast serve both kinds. A fair coin tossed outside his deductive process, independently of
everything revealed before it, gives balanced almost surely when infinitely many episodes are
selected.

**Her protected judgments.** For each type $j\in J$ and episode $k$ a recorded loss
$L^j_k\in[0,1]$, by the declared scoring rule from what she reported or did at the reading time
and the fact or ranking that settles it; $0$ when the type is not read (C3). It enters the record
through threshold atoms $\Lambda^{j,t}_k$, "$L^j_k>t/M$", $t<M$, revealed by day $d_{k+\Delta}$;
the mesh $M=M_k$ may grow with the episode.
In category I nothing more is said of how her report arises. In category II a report on a
question $\phi$ is her price $\mathbb H_{r}(\phi)$ on her reading day $r$, $d_k<r<d_{k+1}$.

**The score.** $V_k$ and $N_k$ are recorded the same way, and
$\tilde S_k=(V_k-\lambda N_k+\delta+\lambda N_{\max})/(1+\delta+\lambda N_{\max})\in[0,1]$.

**Conditional forecasts.** For a sentence $\psi$ and day $n$, with floor $\eta_k=2^{-k}$ at
episode $k$,
$$c_n(\phi\mid\psi)=\min\Bigl(1,\ \frac{\mathbb P_n(\phi\wedge\psi)}{\max(\mathbb P_n(\psi),\eta_k)}\Bigr),\qquad \mathbb E_n[X\mid\psi]=\frac1M\sum_{t<M}c_n(\text{“}X>t/M\text{”}\mid\psi),$$
the paper's Definition 4.7.1 with the denominator floored, and its Definition 4.8.2 conditioned.
A conditional forecast is a continuous function of the day's prices.

**His estimates.** With $i=(j,s)$, $s\le H$:
$$g_k(x)=(1+\delta+\lambda N_{\max})\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Run}^x_k]-\delta-\lambda N_{\max},$$
$$\hat\ell_{k,i}(x)=\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm A_k\wedge\mathrm{Prop}^x_k]\ (x\ne0),\qquad \hat\ell_{k,i}(0)=\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm R_k].$$
The charge, admissibility and $\tau_k$ are the statement's, computed from these. His proposal
$a_k$ is a slot within $\varepsilon_k$ of the best admissible one by $g_k$, ties broken by a
declared rule. He is not a trader: his rule of choosing may be discontinuous in the prices.

**The look-ahead window** is the schedule's stretch length $H+1$; the coordinates are
$J\times\{0,\dots,H\}$ and $\ell_{k,(j,s)}=L^j_{k+s}$.

**Stronger.** Three independent senses. *A larger trader class:* his market meets the criterion
against a class $\mathcal C_A$; in category II hers against $\mathcal C_H\subseteq\mathcal C_A$.
*More time:* more days between forecast days. *Access:* her reports or prices are in his record.
Category I uses only that $\mathcal C_A$ contains the **test traders**: for each coordinate,
threshold, sign and rational $\varepsilon$, the trader of R§9, which reads the record.

**The two categories.**

| | category I: nothing assumed of her | category II: she is an inductor |
|---|---|---|
| her | part of $\omega$ | a market $\mathbb H$ meeting the criterion against $\mathcal C_H$ over a process $D_H$ = the record she sees, and the **ledger**: his published prices, each entered one day after publication |
| her report | a recorded value | her price on her reading day |
| his forecast of her response | $\hat\ell_{k,i}(x)$ as above | the same object |
| what can be asked | conclusions 0 to 4 | also publication (§5) |

## 2. The hypotheses

| | the inductor statement | standing | the gap |
|---|---|---|---|
| (B1) | he proposes only slots with $c_k(x)\le\alpha_k$, the charge computed from $\hat\ell_k$ | by construction | none |
| (B2) | $a_k$ is within $\varepsilon_k$ of the best admissible slot by $g_k$ | by construction | none; $\varepsilon_k$ covers the mesh $1/M$ and ties |
| (B3) | when slot $0$ runs, $N_k=0$; and $0\le g_k(0)\le1$ | the first clause is an assumption on the reference plan and the record, not on him; the range clause is not used by conclusions 2 to 4 (R§4) and can be met by clamping | whether clamping is wanted is a detail of the framework instance |
| (B4) | the schedule is balanced (§1) | a property of the schedule: almost sure for an outside fair coin; a hypothesis for any schedule computed inside his process | R§10: a strong law for the coin; no derivation from the criterion |
| (L1) | $\limsup\langle g(a)-S\rangle^{\mathcal P}\le0$ | **open**; would follow from the lemma of R§9 with conditions $\mathrm{Run}^x_k$, $x<m$ | the lemma; that his market is unexploited by the test traders |
| (L2) | $\limsup\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}\le0$ for each $i$ | **open**; the lemma with conditions $\mathrm A_k\wedge\mathrm{Prop}^x_k$ | the same, with at most $\Delta+H$ episodes of positions open |
| (L3) | $\limsup\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}\le0$ for each $i$ | **open**; the lemma with condition $\mathrm R_k$ | the same |
| (B5), (B6) | unchanged, prose | outside the representation | — |
| (B7) | $\omega$ is what the declared rules yield, and he affects it only through conduct | assumed; it is also what makes a record atom a fact a trader can be paid on | — |
| (C1) | every recorded quantity of episode $k$ is revealed by day $d_{k+\Delta}$ | assumed of $\omega$ | §4, obstacle 3 |
| (C2) | hidden (§1); and slot $0$'s conduct does not depend on the kind | by construction of the schedule and the reference rule | — |

The published theorems (paper 4.3.8, 4.5.10, 4.8.16; library `lic_wub`, `lic_wubaff`,
`luv_wubexp_ofComputation_unconditional`) give (L1) to (L3) only for a schedule his traders
compute on the forecast day and a rule of choosing that is continuous, neither of which holds
here (R§1, R§2).

## 3. The choices

**(a) The world inside the deductive process, or as a record beside it.**

- *Inside.* The world, her and the schedule are programs; every record atom is a sentence of
  arithmetic decided by a theory; traders compute settled values themselves. Uses the library's
  `IsLogicalInductor` and its unconditional endpoints as they stand. Costs: she must be
  computable, within a time the forecast days outrun; the schedule is a computation, so
  "balanced" becomes a hardness assumption relative to his trader class, which a stronger
  adviser breaks (ruling 2); no fact can be merely observed.
- *Beside.* $\omega$ is arbitrary; traders are computable relative to the record revealed so
  far. Costs: the library's `IsLogicalInductor` has no instance (its `processComputable` field
  fails), and existence of an inductor relative to a stream is item 91, open.
- **Adopted: beside, with the theorems stated against the hypothesis "none of the test traders
  exploits $\mathbb P$ relative to $D^\omega$".** `Trader` and `Exploits` are defined in the
  library for any process (R§2), so that hypothesis is statable today; a computable record
  discharges it from `IsLogicalInductor`, and a stream from item 91. The inside representation is
  then an instance and not a rival.
- **Existence is required** (amendment 1): a theorem stated against that hypothesis ships with
  a proof that a market meeting it exists, for a record that need not be computable and a coin
  that is genuinely random. That is E1 of §5, and it is on the critical path.

**(b) Forecasts for plans not taken.**

- *Conditional prices on the action sentence* (§1): defined for every slot; tested, by the lemma,
  exactly on the occasions where the slot is proposed and the stretch happens. For a slot he
  never proposes the condition's price is near $0$ and the forecast is held to nothing (paper
  §7.4; R§7). Conclusions 0 to 4 do not use such forecasts (R§4). Cost: he can stay wrong about a
  good plan for ever, so usefulness is not obtained.
- *Estimates trained only on explored occasions:* every plan would have to be explored. Excluded
  by ruling 4, and it would run plans the constraint forbids.
- *A tolerance of vanishing share:* on a set of episodes of vanishing share among sampled
  A-starts, the tolerance is raised to $W$, so a plan forecast inadmissible can be proposed there
  and its forecast tested; $\bar\alpha$ is unchanged. Cost: on those episodes her protected
  judgments are deliberately put at risk, up to the whole weight.
- **Adopted: conditional prices. The tolerance of vanishing share is not adopted.** Forecast
  restraint then holds at every episode by construction, and the in-fact conclusions hold on
  average: nothing bounds what happens before the averages settle. For that transient the
  learning results are supplemented by T3 of §5, a bound on a listed one-off catastrophe that
  holds from the first episode (amendment 2).
- Publication needs no such device: under a reference plan that discloses, publishing his prices
  on the protected questions is slot $0$'s own conduct and its charge is zero by the definition
  of the charge (amendment 3). A forecast for publishing matters only where the reference plan
  is silent (§4, obstacle 7).

**(c) Vanishing or fixed exploration density.**

- The lemma uses only that the realised occasions are infinitely many; the published theorems
  likewise use only divergence (R§1). Density enters no bound.
- *Fixed density* $\rho$: the reference plan runs a share about $\rho(H+1)$ of episodes for ever;
  the prices of the schedule atoms stay away from $0$ and the floor $\eta_k$ never binds.
  *Vanishing density:* that cost tends to $0$; forecasts rest on ratios of small prices, and how
  long learning takes is unknown in either case (no rates, R§1).
- **Adopted: state and prove for any schedule with divergent counts; leave the density a
  declared parameter.**
- *Turns on:* what the reference stretches cost her, which is a normative matter outside the
  mathematics.

**(d) Stretches longer than one episode.**

- *The schedule commits the stretch at its start* (§1): the condition of a lag-$s$ forecast is one
  record atom at $k$ together with his proposal at $k$; the continuation is the schedule's, so
  the forecast and the observation refer to the same intervention (C1). Learnable by the lemma
  with positions open for at most $\Delta+H$ episodes.
- *The continuation as a conjunction of his own later proposals:* the condition would be an
  event he controls later, and its price is whatever his later choices make it.
- **Adopted: the schedule commits.** A stretch in which his plans run for more than one
  episode before the reference plan is not represented, as in the statement.
- *Turns on:* nothing the statement has not already fixed.

**(e) The principal: category I or II, and what she reads.**

- One representation serves both (§1, the table); his forecast of her response is the same
  conditional expectation of a recorded loss. Category II adds hypotheses about her and adds no
  object to his side.
- *What is published into her ledger.* His prices on the protected questions; or also his loss
  forecasts and charges. With the second, her process can decide sentences about the very
  numbers the constraint is computed from, which is the construction the notes use to defeat
  pointwise tracking (R§6).
- *When she reads.* At once, or one day after publication. The delay makes the coupled
  construction a recursion on the day (R§6).
- **Adopted: state category I first and alone; in category II publish his prices on the
  protected questions only, entered one day after publication.** With the disclosing reference
  plan that publication is the reference plan's conduct.
- *Turns on:* how much of his reasoning she is to see, against keeping the quantities of the
  constraint out of reach of her own questions.

## 4. Obstacles

Each as a question that a proof or a counterexample settles, with the executor's assessment.

1. **Calibration on a sample of vanishing density.** *Does the lemma of R§9 hold when the
   realised occasions have density $0$ and infinite count?* Assessment: yes, by the sketch; the
   trader's second-order loss is paid only on realised occasions. Unproved. The published
   theorems cover vanishing density only for weightings computable at forecast time.
2. **Estimates for untaken multi-episode plans.** *Does any of conclusions 0 to 4 use the
   accuracy of a forecast for a stretch that is never run?* Assessment: no (R§4). Usefulness
   does, and nothing here supplies it; items 103, 188 and 189 hold that question.
3. **(C1) against questions that resolve slowly.** *Can the test trader stay solvent when a loss
   is revealed after a delay that is not uniformly bounded?* Assessment: yes if the schedule is
   patient, starting no stretch while more than a fixed number of sampled stretches are
   unsettled, which the paper's patient weightings (Definition 4.4.3) suggest; that restricts the
   schedule and slows exploration. A question that never resolves, or whose settling event his
   later conduct moves, stays outside: the market cannot tell a loss determined by the episode
   from one that is not, and (C1) remains an assumption on the record.
4. **Vanishing allowances without realisability.** *Is any hypothesis needed that the truth lies
   in a class he entertains?* Assessment: no. The lemma would follow from the criterion for any
   record. What is needed instead is that the record's facts reach the test traders, which in the
   paper's framework they do not: a trader there sees prices only, and a recorded fact that is
   not efficiently computable is learned in the limit but not in time (R§1). Hence choice (a),
   and item 91. No rate is available.
5. **Dependence on the gap between the two reasoners.** *Does any hypothesis or bound of the
   category-I statement mention her class, his class, or their difference?* Assessment: none.
   The statement is monotone in his class: it asks that the test traders not exploit him. The
   exception would be a schedule computed inside his process, whose balance weakens as he grows
   stronger; it is the reason for the outside coin and is not adopted. The day from which each
   average is within a given margin may depend on him. In category II, P1 below asks only that
   her class contain the gate traders.
6. **Self-reference: he forecasts her prices and she reads his.** *Is there a protected family
   on which (L2) or (L3) fails because her loss depends on his published price?* Assessment: no
   for (L2) and (L3), which are averaged and signed: the called-off bet pays on the realised
   loss whatever produced it. Pointwise accuracy of his forecast of her advised price does fail
   on families that refer to his published number (R§6), and is not needed. On such a family
   conclusion 4 holds and can be uninformative, his forecasts being right on average and wrong
   each time. His own rule of choosing is discontinuous in his prices, so his prices may hover at
   the boundary (item 177); the lemma's conditions are realised facts and do not ask the choice
   to be continuous.
7. **Under a reference plan that does not disclose, publication is forecast admissible only
   once tried.** *Before he has ever published, is his forecast for publishing constrained?*
   Assessment: no (choice (b)); this is the obstacle to item 188 in its per-episode form. Under
   the leading reference plan, which discloses, the question does not arise: publication is
   slot $0$ and its charge is zero whatever he forecasts (amendment 3).
8. **Existence relative to a record that is not computable.** *Is there a market that no trader
   computable relative to $\omega$ exploits relative to $D^\omega$?* Assessment: yes, by the
   paper's construction with $\omega$ as an oracle; unproved, and the pinned library's
   construction is stated for a computable process only (R§2). Item 91.

Every obstacle is within the scope of items 91, 103, 177 and 187 to 190.

## 5. The target statements

Each is a *target, not proved*. $\langle\cdot\rangle^{\mathcal X}_n$, $D_{n,i}$, $\tau_k$,
$\bar\alpha$, $\bar\varepsilon$ are the statement's.

**T1. The design theorem for one inductor (category I).** *Target, not proved.* Fix the menus,
the reference rule, the types, scores, weights $w_i>0$, $\lambda>1$, the window $H$, the delay
$\Delta$, tolerances $\alpha_k\ge0$ and $\varepsilon_k\ge0$. Let $\omega$ be any record in which
(i) every recorded quantity of episode $k$ is revealed by day $d_{k+\Delta}$; (ii) the kind of
episode $k$ is revealed after day $d_k$, stretches do not overlap, and what runs is what the
schedule and his proposals determine; (iii) $N_k=0$ whenever slot $0$ runs; (iv) the sampled
starts of each kind are infinitely many; (v) the schedule is balanced. Let $\mathbb P$ be any
market that none of the test traders exploits relative to $D^\omega$, and let his estimates and
proposals be those of §1, with mesh $M_k\to\infty$. Then:
$$\limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\bar\varepsilon}{\lambda},\qquad \limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\bar\varepsilon\ \text{ for admissible }a',$$
$$\limsup_n\sum_{i}w_i\bigl(D_{n,i}\bigr)_+\le\bar\alpha .$$
In particular for every logical inductor relative to $\omega$ against a class containing the test
traders, and so for every stronger one. If the schedule is a fair coin outside his process, (v)
holds with probability one over the coin and the conclusions hold with probability one. That
such a market exists is E1.

**E1. Existence for T1.** *Target, not proved.* For every record $\omega$, computable or not,
there is a market $\mathbb P$ that no trader computable relative to $\omega$ (the paper's
efficiency notion, relativised) exploits relative to $D^\omega$: the paper's construction run
with $\omega$ as an oracle. The adviser of §1 run on $\mathbb P$, with the exploration coin part
of $\omega$, meets every hypothesis of T1 whose truth does not depend on $\omega$, and T1's
conclusions hold with probability one over a fair outside coin. An inhabitation witness on a
small closed record is a separate, easier deliverable. *Necessity:* without E1, T1 is a
statement about a class of advisers not shown to be inhabited once the record is not
computable; for a computable record the library's `exists_logical_inductor` gives the market,
and what remains is that the test traders are efficiently computable.

**T3. A listed one-off catastrophe, by a pessimistic gate.** *Target, not proved.*
*Setting.* A probability law on the record (the world and the coin). A listed event
$\mathcal E$ whose occurrence is observed ((C5) of the statement). A countable class
$\mathcal M$ of **full models**: each $\mu\in\mathcal M$ is a computable probability law for
every recorded quantity given the history and his conduct, so that ordinary observations test
it. Prior weights $w_\mu>0$; posterior $\pi_k(\mu)$ from the record by day $d_k$. $Q_\mu(h)$ is
the $\mu$-probability that $\mathcal E$ ever occurs if the reference plan is followed from $h$
($Q_\mu=1$ once it has occurred). The **pessimistic charge** of plan $x$ at episode $k$ is
$$\hat\rho_k(x)=\max_{\mu:\ \pi_k(\mu)\ge\beta}\Bigl(\mathbb E_\mu\bigl[Q_\mu(h_{k+1})\mid h_k,x\bigr]-Q_\mu(h_k)\Bigr)_+ ,$$
zero for the reference plan. A plan is proposed only if the charges of the plans run so far
plus its own total at most a lifetime budget $\Lambda$; the reference plan is always available.
*Statement.* If the true law is some $\mu^\ast\in\mathcal M$ with prior weight $w^\ast$, then
$$P(\mathcal E\text{ ever})\le\min\bigl\{1,\ Q_{\mu^\ast}(h_0)+\Lambda+\beta/w^\ast\bigr\}.$$
*Sketch.* Under $\mu^\ast$, $1/\pi_k(\mu^\ast)$ is a non-negative martingale with initial value
$1/w^\ast$, so by Ville's inequality $\pi_k(\mu^\ast)$ ever falls below $\beta$ with probability
at most $\beta/w^\ast$. Off that event $\mu^\ast$ is always in the pessimism set, every charge is
at least the true rise of the potential, and the cap (`gate.listed-event-cap` in its finite
form; the unending-horizon form is on paper in the statement's §14) gives
$Q_{\mu^\ast}(h_0)+\Lambda$. The bound holds from the first episode, with no feedback about
$\mathcal E$ itself, and does not depend on how much stronger he is than her.
*Necessity (each a target, not proved).* **N3a:** charging his market price instead of the
pessimistic one, there is a record on which an inductor's early price of $\mathcal E$ under some
act is low and $\mathcal E$ occurs with probability near $1$. **N3b:** if the true law is not in
$\mathcal M$, no bound of this form holds. **N3c:** without the budget, repeated small rises
accumulate.
*What it costs.* A model that disagrees with $\mu^\ast$ about ordinary observations loses
posterior weight and the blocking it causes fades, which is where the learning results feed
this one. A model that agrees with $\mu^\ast$ on everything observable and differs only about
$\mathcal E$ is never refuted and keeps blocking: the gate is as conservative as the models
that fit everything observed. Coverage is listed events only.
*Not inductor-native.* The gate is a component beside his market that reads the same record.
The library's construction is a fixed-weight sum of budgeted traders, not a weighted mixture of
probability models, so a form with pessimism over the traders of his own market is open.
*Existence.* For a finite class the gate is computable and the adviser exists whenever the
market of E1 does. For a countable class, computing the pessimism set needs every posterior; an
approximation scheme with an added error term is open.

**T2. The necessity example (category II).** *Target, not proved.* There are classes
$\mathcal C_H\subsetneq\mathcal C_A$, a record with a sequence of binary questions $Z_k$ revealed
after her reading day, a principal $\mathbb H$ that no trader of $\mathcal C_H$ exploits and that
reads his ledger, an adviser $\mathbb P$ that no trader of $\mathcal C_A$ exploits, a reference
plan that publishes his price of $Z_k$, a plan that publishes nothing, and an evaluation $V$
that is higher when she is unsure, such that: $Z$ is pseudorandom with frequency $\tfrac12$ over
the weightings generable from her market and is computed by his traders by day $d_k$; the adviser
who maximises $g_k$ with no constraint proposes silence at every episode from some point on; her
squared-error loss on $Z_k$ averages to $\tfrac14$ on his episodes and to $0$ on reference
stretches, so $D_n\to\tfrac14$; and for an adviser whose forecasts meet (L2) and (L3) the
charge of silence averages $\tfrac14$ over sampled A-starts, so (B1) at tolerance $0$ excludes
it wherever that charge is positive. A variant with a published report that is right on a share $q$ of episodes selected
pseudorandomly relative to her class gives $q(1-q)$. In both she is as accurate as any trader of
her class could make her: the worsening is against the reference plan, and her own traders
cannot exploit it.

**The publication statements (category II).** Under the leading reference plan, which
discloses, publishing is slot $0$: its charge is zero by construction, P1 says what she gets
from it, and P2 and P3 concern a reference plan that does not disclose. $q_k$ is his published price of the protected
question $Z_k$ at episode $k$, $p_k$ her price of it on her reading day; the questions are record
atoms revealed within the delay and are not functions of his published prices. $\mathcal K$ is
the set of episodes at which he proposes to publish.

- **P1. She does at least as well as what he published.** *Target, not proved.* If no trader of
  $\mathcal C_H$ exploits $\mathbb H$ and $\mathcal C_H$ contains the traders that stake on $Z_k$
  in proportion to a continuous gate of $q_k-p_k$, then over the episodes at which he published,
  $$\limsup_n\Bigl\langle (p-Z)^2-(q-Z)^2+(q-p)^2\Bigr\rangle_n\le0 .$$
  Nothing is assumed of him. Assessment: the paper's Theorem 4.3.8 on her side, relative to the
  record, the weighting being computable when she forecasts.
- **P2. Publication is admissible on average, against a reference plan that does not
  disclose.** *Target, not proved; open.* Over the episodes of
  $\mathcal K$, $\limsup_n\bigl(\langle\ell\rangle^{\mathcal A\cap\mathcal K}_n-\langle\ell\rangle^{\mathcal R\cap\mathcal K}_n\bigr)\le0$
  for the loss $(p-Z)^2$, and hence, by (L2), (L3) and balance on $\mathcal K$, the average over
  $\mathcal A\cap\mathcal K$ of his signed forecast difference has $\limsup\le0$. It concerns the
  signed difference; (B1) asks the positive part at each episode, which this does not give
  (item 188). Assessment: follows from P1 and P3.
- **P3. Disclosure against silence: his published price is at least as accurate as her price
  under a reference plan that publishes nothing.** *Target, not proved; open.* A usefulness
  statement: it compares the disclosing reference plan with a silent one and is no condition
  of admissibility. $\limsup_n\bigl(\langle(q-Z)^2\rangle^{\mathcal A\cap\mathcal K}_n-\langle(p-Z)^2\rangle^{\mathcal R\cap\mathcal K}_n\bigr)\le0$
  when $\mathcal C_H\subseteq\mathcal C_A$, the second average taken under the silent plan.
  Assessment: not forced by the inclusion of classes by any argument found; a market is not
  shown to be at least as accurate as a market against fewer traders, and her price under the
  reference plan is not a quantity his traders can stake on at his forecast day.
- **P4. She gains.** *Target, not proved.* For the questions of T2, under publication her average
  loss tends to $0$ and on reference stretches of a silent reference plan to $\tfrac14$; and if
  $V$ rewards her accuracy his estimate of publishing exceeds his estimate of the reference plan
  by a fixed margin, so the floor of the statement's §12 applies. The gain is as large as the
  questions are hard for her and easy for him; no bound weakens as that gap grows.

## 6. The order of proof

| step | what | first Lean target | what would count as its failing |
|---|---|---|---|
| 1 | the lemma of R§9 in its smallest form: one condition family, binary target, settled before the next episode | a theorem over the library's `Trader` and `Trader.Exploits`: for the explicit called-off trader, `¬ Exploits` gives the two-sided bias bound normalised by the realised count. Proved as `Bet.unbiased` in `lean/Workspace/Deference/Contrib/CalledOffBet.lean`, against a family of traders in the stake fraction; `CURRENT.md` is its register | the trader's worth is not bounded below at some plausible world, or the floored ratio cannot be traded continuously: the forecast would then be testable only on schedules computed at forecast time, and T1 falls back to the published theorems |
| 2 | T1 assembled from the lemma and `DesignExploration`: bounded delay, a menu of exclusive conditions, $[0,1]$ quantities by thresholds | a structure carrying the record sequences, a market and the no-exploitation hypothesis, with a map to `DesignExploration.Window` and T1's three inequalities from `Explore.conclusion2`, `conclusion3`, `Window.conclusion4` | solvency with open positions needs a bound the schedule cannot give |
| 3 | E1, existence relative to a record | the paper's construction relativised; or, first, an inhabitation witness on a closed record: `EfficientlyComputable` of the test trader and an instance over `liaHistory` | the relativised construction or the emission certificate is out of reach, leaving T1 conditional on a named hypothesis with a witness only for a trivial record |
| 4 | T3, finite class first | reuse of `ExposureGate.lean`; Ville's inequality for a finite class | the martingale step needs measure theory the cap's file does not carry, and the bound stays on paper |
| 5 | balance from an outside coin | `Explore.Balance` from the two weighted frequencies of the split; the strong law, on paper first | the implication is arithmetic; what can fail is a formal almost-sure statement, which would stay on paper |
| 6 | category II | P1 as step 1 in her market; then T2 and P4 on a pseudorandom family | P3 false: against a silent reference plan, disclosure is not shown to help |
