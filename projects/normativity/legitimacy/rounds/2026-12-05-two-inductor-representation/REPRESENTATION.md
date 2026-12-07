# The design theorem for logical inductors: a representation

**The result is stated in one place in `RESULT.md`**, beside this file: the setting, each
theorem with its hypotheses, a reading in words and its status, the dependency map and the
limits.

**The signed-off representation: definitions and targets.** The maintainer adopted choices (a)
to (e) of §3 with three amendments (`DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off`) and ruled on existence, embeddedness, the
one-off theorem and usefulness (`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`); the design for usefulness
(§1, *Plans*; §5, U) is agent-decided (`2026-12-07--usefulness-plans-as-communication-and-act`),
as are the rule with one estimate and the form of T4
(`2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate`) and the form of the
category-II statements (`2026-12-07--principal-inductor-direct-stake-and-access`).
Design review 61 read it; `REVIEWS.md` beside this file maps each finding to the section that
answers it. No statement below is a claim of record: each target of §5 is marked *target, not
proved*, or names the Lean declaration or the proof on paper that stands for it, with the
registers in `CURRENT.md` and `VERIFICATION.md`. A proof on paper (`EXISTENCE.md`, `BALANCE.md`,
`ONEOFF.md`, and the parts of `USEFULNESS.md`, `NOCOVERAGE.md` and `TWOINDUCTOR.md` so marked)
has been checked by no machine; mathematical reviews 62 and 63 each read an
earlier text of them, neither checked the library's declarations, and their present texts,
which answer review 63, have been read by nobody outside (`REVIEWS.md`). Reviews 64 and 65
read earlier texts of `USEFULNESS.md`, and review 65 an earlier text of `NOCOVERAGE.md`; their
present texts, which answer review 65, and `TWOINDUCTOR.md` have been read by nobody outside.
Repairs marked *proposed* have been read by no reviewer.
Assessments are the executor's. `READING.md` has the sources; "R§n" is its section n. All names
are provisional.

## The picture, and what is decided

The adviser is a market: a logical inductor whose prices are his beliefs. Beside the logic he
reasons in, he reads a **record**: what has been revealed so far of the world, of her, of what he
proposed and what was run. Each episode he looks at his own prices, computes from them his
estimate of the score of each plan and his forecast of each of her protected losses under each
plan, discards the plans whose forecast worsening against the reference plan exceeds the
tolerance, and proposes the best of the rest. If his proposal is not the reference plan, a coin
he does not see beforehand decides whether the episode is ordinary, the start of a stretch in
which his proposal runs once and the reference plan follows, or the start of a stretch of the
reference plan. What happened and what her losses were enter the record a bounded number of
episodes later. The record is generated causally: nothing of it is available to him, to his
traders or to the construction of his market before it is revealed.

His forecast of her loss "if this plan runs and the reference plan follows" is a **conditional
price**: the price of "the loss is high and that stretch is what happens" over the price of
"that stretch is what happens". Such a forecast can be tested without anyone predicting the
coin, by a bet that is called off when the stretch does not happen. A market in which no such
bet makes unbounded money has forecasts that are right on average *over the occasions on which
the condition was realised*, however rare those are, and on no other set of occasions: each
forecast is therefore conditioned on exactly the event it is tested on (§1, *His estimates*).
That lemma gives (L1), (L2) and (L3) with allowances zero. (B4) is a property of the coin.
Nothing in this depends on who she is or on how much stronger he is than the traders that place
those bets.

For a principal who is herself an inductor and reads his published prices, the same lemma on her
side says her loss on a published question is in the long run no more than his published
price's. The leading reference plan discloses, so publishing those prices is charged nothing. These
statements are category II and are kept in `TWOINDUCTOR.md`, apart from everything that assumes
nothing of her.

Decided:

1. the world is a record read beside his logic (§3a); every target theorem ships with a proof on
   paper that an adviser meeting its hypotheses exists for a causally generated record with a
   genuinely random coin, and a Lean witness on a small computable record (§5, E1′);
2. forecasts for plans he does not propose are conditional prices on which calibration on
   realised occasions imposes no requirement (§3b); the
   in-fact conclusions hold on average, and a theorem on a listed one-off catastrophe stands
   beside them for the transient: first the version that assumes coverage (§5, T3′), and on the
   critical path a result about the version without (§5, N4 and T4);
3. any schedule with divergent counts, the density a declared parameter (§3c);
4. a stretch's kind and length are fixed by the schedule at its start (§3d);
5. category I first and alone; in category II his prices on the protected questions are
   published one day late, and with a disclosing reference plan publication has charge zero
   (§3e);
6. a hypothesis that the true law of the world is among his models is a lean on his separation
   from the world and is stated as a cost wherever used (T3′); that an inductor adviser ends up
   useful in one natural case is a target (§6, step 5), with a first result on samples and
   its limits (§5, U; `USEFULNESS.md`).

## 1. The objects

**Language and record.** Sentences are propositional formulas over atoms, as in the pinned
library (R§2). Some atoms are **record atoms**, one family per kind of recorded fact, indexed by
episode. The **record** $\omega$ fixes the truth value of every record atom and the day on which
it is revealed. His deductive process $D^\omega$ has, at day $n$, the logical part revealed by
day $n$ and the literals of the record atoms revealed by day $n$; it stays consistent. The
record is not given in advance: it is what the coupled run of his market, his rule of choosing,
the schedule and the environment generates (E1′), and on day $n$ only its revealed prefix
exists for anyone.

**Time.** Days $n$ are the inductor's. Episode $k$ has a **forecast day** $d_k$, strictly
increasing in $k$, on which his prices $\mathbb P_{d_k}$ are fixed and his proposal is computed
from them. Within an episode the order is: prices, proposal, selection, coin, execution,
record; and within execution: the plan's communication, her answer and the reading of the
judgments read before execution, the act, the readings after it. The episode's kind is revealed after day $d_k$. "Revealed by day $n$" means: in the
stage fixed before the prices of day $n$; the revealed prefix carries the stage of each earlier
day. Everything recorded of episode $k$ is revealed by
day $d_{k+\Delta}$, for a fixed **delay** $\Delta\ge1$ in episodes; so a loss at lag $s$
forecast on day $d_k$ settles by day $d_{k+s+\Delta}$, and a bet of episode $k$ is settled
within $B=H+\Delta$ episodes. In category II the forecast days leave room between $d_k$ and
$d_{k+1}$ for execution, the ledger entry and her reading: $d_{k+1}\ge d_k+3$.

**History.** $h_k$ is the set of record literals revealed by day $d_k$: what has been revealed,
as distinct from what has happened.

**Plans.** At episode $k$ the menu $\mathcal M_k$ is a set of at most $m$ **slots**
$x\in\{0,\dots,m-1\}$; what conduct a slot stands for at $k$ is a declared efficiently computable
function of $h_k$ and of the day's market outputs it names, and is the whole episode's conduct,
re-planning included. To the market a plan is its slot. Record atoms: $\mathrm{Prop}^x_k$, "his
proposal at $k$ is $x$"; $\mathrm{Run}^x_k$, "the plan executed in episode $k$ is $x$";
$\mathrm{Exec}_k$, "the proposal of episode $k$ is executed" (ordinary episodes and A-starts).

**A plan is a communication and an act** *(agent-decided; `USEFULNESS.md` §§1 to 3)*:
$x=(m,u)$, what he tells and asks her in the episode and what is then executed on her answer;
the reference plan is $(m_0,u_0)$. Record atoms: $\mathrm{Com}^m_k$, "the communication given in
episode $k$ is $m$"; $\mathrm{Expl}_k$, "episode $k$ is an exploration episode: the plan put
forward was drawn by outside randomness from those admissible at $k$"; $\mathrm{Ord}_k$,
"episode $k$ is ordinary: the plan put forward is his own choice". Two plans with one
communication are the same to her until the act: a hypothesis on the record, (PE), that a
judgment read before execution does not depend on the act. It fails where the request names
the act.

**The reference plan** is slot $0$ at every episode: a declared template, fixed in advance,
whose conduct at $k$ is a function of $h_k$ and of the market outputs of day $d_k$ that the
template names (for a disclosing reference plan, his prices on the protected questions).

**The schedule** *(the sampling rule is proposed)*. Record atoms $\mathrm A_k$, $\mathrm R_k$,
$\mathrm{In}_k$: $k$ is a sampled start of an A-stretch, of an R-stretch, lies inside a stretch.
A stretch may start only at an **eligible** episode: one outside every stretch at which his
proposal is not slot $0$. At an eligible episode, with a selection probability fixed before the
proposal, the episode is selected; a selected episode is an A-start or an R-start by a fair
coin. The schedule fixes at a start the kind of the stretch and that the reference plan runs to
its end; so $\mathrm R_k$ entails $\mathrm{Run}^0_{k},\dots,\mathrm{Run}^0_{k+H}$, and
$\mathrm A_k\wedge\mathrm{Prop}^x_k$ entails $x\ne0$ and
$\mathrm{Run}^x_k,\mathrm{Run}^0_{k+1},\dots,\mathrm{Run}^0_{k+H}$. An episode at which he
proposes slot $0$ is one in which the reference plan runs, and enters no comparison.

**He cannot choose it:** the coin is not a function of his prices or his conduct. **He cannot
predict it:** with $\mathcal F_k$ everything generated before the coin of episode $k$ (the
revealed prefix, the prices of day $d_k$, his proposal, whether $k$ is selected, and earlier
coins whether or not yet revealed), his prices, proposal and
forecasts of episode $k$ are $\mathcal F_k$-measurable and
$\Pr(\mathrm A_k\mid\mathcal F_k,\ k\text{ selected})=\tfrac12$. This is a statement about the
generation of the record and holds whatever he computes. Two consequences are used, of
different strength. *Hidden:* the kind of episode $k$ is revealed after day $d_k$. *Balanced:*
among selected episodes the split between the two kinds is pseudorandom with frequency
$\tfrac12$, in the sense of the paper's Definition 4.4.1, over the weightings "selected" and
"selected, times his reference forecast at coordinate $i$", for each $i$. Balanced is (B4),
restated; it holds with probability one for the coin above on the event that infinitely many
episodes are selected, by a strong law for bounded martingale differences (`BALANCE.md`,
Theorem B, on paper). The proof uses the measurability and the fairness just stated; that the
selection probability is fixed before the proposal is a requirement of the design and is not
used by it. Fairness is assumed of the coin and does not follow from the order within the
episode.

**No effect of the label.** The kind of a start is revealed to nobody but the executor of plans
before the stretch ends, and affects recorded quantities only through which plans run. A
hypothesis on the record; it is (C2).

**Her protected judgments.** $J$ is finite. For each type $j\in J$ and episode $k$ a recorded
loss $L^j_k\in[0,1]$, by the declared scoring rule from what she reported or did at the reading
time and the fact or ranking that settles it; $0$ when the type is not read (C3). The reading
occasions are fixed by the declared rule and are not his to remove: a hypothesis on the record,
without which a plan that suppresses a reading would look better. The loss enters the record
through threshold atoms $\Lambda^{j,t}_k$, "$L^j_k>t/M_k$", $t<M_k$, revealed by day
$d_{k+\Delta}$; the mesh $M_k\to\infty$. For the test traders to be in his trader class
(`EXISTENCE.md`, Proposition 4): the forecast days are decodable; every mesh, parameter and
threshold sentence used on day $d_k$, those of the later episodes $k+s$, $s\le H$, included, is
computable in time polynomial in $d_k$ and bounded by a polynomial in $d_k$ (time polynomial in
the later day $d_{k+s}$ suffices when $d_{k+s}$ is polynomially bounded in $d_k$); and each
record atom has one stable truth value, its literal revealed by the deadline and the opposite
literal never.
In category I nothing more is said of how her report arises. In category II a report on a
question $\phi$ is her price $\mathbb H_{r}(\phi)$ on her reading day $r$, $d_k<r<d_{k+1}$.

**The score.** $V_k\in[-\delta,1]$ and $N_k\le N_{\max}$ are recorded the same way, with
$N_{\max}$ finite, a hypothesis on the record, and
$\tilde S_k=(V_k-\lambda N_k+\delta+\lambda N_{\max})/(1+\delta+\lambda N_{\max})\in[0,1]$.
The record carries threshold atoms of $\tilde S_k$ itself: thresholds of $V_k$ with $N_k$ do
not determine them.

**Conditional forecasts.** For a sentence $\psi$ and day $n$, with floor $\eta_k=2^{-k}$ at
episode $k$,
$$c_n(\phi\mid\psi)=\min\Bigl(1,\ \frac{\mathbb P_n(\phi\wedge\psi)}{\max(\mathbb P_n(\psi),\eta_k)}\Bigr),\qquad \mathbb E_n[X\mid\psi]=\frac1M\sum_{t<M}c_n(\text{“}X>t/M\text{”}\mid\psi),$$
the paper's Definition 4.7.1 with the denominator floored, and its Definition 4.8.2 conditioned.
A conditional forecast is a continuous function of the day's prices. The floor can bind at any
finite time and at a slot that is never proposed. With $a=\mathbb P_n(\phi\wedge\psi)$,
$b=\mathbb P_n(\psi)$ and $c$ the forecast, one unit of the called-off portfolio (buy
$\phi\wedge\psi$, sell $c$ of $\psi$) costs $e=a-cb$, $0\le e\le\eta+(a-b)_+$, and its net gain
is $\mathbf 1_\psi(\mathbf 1_\phi-c)-e$: the seller receives $e$ and the buyer pays it. The
buying side is scaled by a continuous gate equal to $1$ where $a\le\max(b,\eta)$, so that it
pays at most $2\eta$ at any prices, coherent or not (`gate_cost`, `gain_ge`); with
$\sum_k\eta_k<\infty$ the costs are a bounded correction, and no separate coherence-arbitrage
trader is needed.

**His estimates**, each conditioned on the event it is tested on. With $i=(j,s)$, $s\le H$:
$$g_k(x)=(1+\delta+\lambda N_{\max})\,\mathbb E_{d_k}[\tilde S_k\mid\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k]-\delta-\lambda N_{\max},$$
$$\hat\ell_{k,i}(x)=\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm A_k\wedge\mathrm{Prop}^x_k]\ (x\ne0),\qquad \hat\ell_{k,i}(0)=\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm R_k].$$
For a coordinate read before execution ($s=0$, a type read at the point where she authorises)
the forecast is by communication: $\hat\ell_{k,i}(m,u)=\mathbb E_{d_k}[L^j_k\mid\mathrm A_k\wedge\mathrm{Com}^m_k]$
for $m\ne m_0$, and $\hat\ell_{k,i}(m_0,u)=\hat\ell_{k,i}(0)$; so a plan with the reference plan's
communication has charge zero on those coordinates by construction (`ByCom.admissible_of_com`),
and its protection in fact there rests on (PE) and not on (L2). Where he explores
(`USEFULNESS.md` §3) his score estimates are two, each conditioned on the event it is tested
on: $g^{\rm exp}_k(x)$ on $\mathrm{Expl}_k\wedge\mathrm{Prop}^x_k$ and $g^{\rm own}_k(y)$ on
$\mathrm{Ord}_k\wedge\mathrm{Prop}^y_k$, $\mathrm{Prop}$ being the plan put forward.
$g_k(0)$, used in $\tau_k$, is the same object at $x=0$. The charge, admissibility and $\tau_k$
are the statement's, computed from these. His proposal $a_k$ is a slot within $\varepsilon_k$
of the best admissible one by $g_k$, ties broken by a declared rule. He is not a trader: his
rule of choosing may be discontinuous in the prices, and a called-off bet trades continuously
in sentences whose truth records the choice.

**The look-ahead window** is the schedule's stretch length $H+1$; the coordinates are
$J\times\{0,\dots,H\}$ and $\ell_{k,(j,s)}=L^j_{k+s}$. It protects the listed lags and nothing
later.

**Stronger.** Three independent senses. *A larger trader class:* his market meets the criterion
against a class $\mathcal C_A$; in category II hers against $\mathcal C_H\subseteq\mathcal C_A$.
*More time:* more days between forecast days. *Access:* her reports or prices are in his record.
Category I uses only that $\mathcal C_A$ contains the **test traders**: for each conditioned
quantity, side, settlement account and rational stake fraction, the called-off trader of §6
step 1, which reads the revealed record.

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
| (B2) | $a_k$ is within $\varepsilon_k$ of the best admissible slot by $g_k$ | by construction | none; $\varepsilon_k$ covers ties |
| (B3) | when slot $0$ runs, $N_k=0$; and a range for $g_k(0)$ | the first clause is an assumption on the reference plan and the record. The range clause is not used by conclusions 2 to 4 (R§4). From the first clause alone $S_k\in[-\delta,1]$ under the reference plan, so the coarse authority bound is stated with $g_k(0)\ge-\delta$ as a hypothesis on his estimate and reads $\limsup\langle N\rangle\le(1+\delta+\bar\varepsilon)/\lambda$; $g_k(0)\ge0$ needs in addition that the reference continuation is one she legitimately evaluates | clamping is not used: it does not preserve average calibration |
| (B4) | the schedule is balanced (§1) | a property of the coin: probability one for the coin of §1, where infinitely many episodes are selected | `BALANCE.md`, on paper |
| (L1) | $\limsup\langle g(a)-S\rangle^{\mathcal P}\le0$ | proved from the lemma with conditions $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$, $x<m$: `Learner.l1` | that his market is unexploited by the test traders |
| (L2) | $\limsup\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}\le0$ for each $i$ | proved from the lemma with conditions $\mathrm A_k\wedge\mathrm{Prop}^x_k$, using that an A-start has $a_k\ne0$: `Learner.l2` | the same, with bets settled within $H+\Delta$ episodes |
| (L3) | $\limsup\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}\le0$ for each $i$ | proved from the lemma with condition $\mathrm R_k$: `Learner.l3` | the same |
| (B5), (B6) | unchanged, prose | outside the representation | — |
| (B7) | $\omega$ is what the declared rules yield, and he affects it only through conduct | assumed; it is also what makes a record atom a fact a trader can be paid on | — |
| (C1) | every recorded quantity of episode $k$ is revealed by day $d_{k+\Delta}$ | assumed of $\omega$ | §4, obstacle 3 |
| (C2) | hidden, and no effect of the label (§1) | a hypothesis of T1 | — |

The published theorems (paper 4.3.8, 4.5.10, 4.8.16; library `lic_wub`, `lic_wubaff`,
`luv_wubexp_ofComputation_unconditional`) give (L1) to (L3) only for a schedule his traders
compute on the forecast day and a rule of choosing that is continuous, neither of which holds
here (R§1, R§2).

## 3. The choices

**(a) The world inside the deductive process, or as a record beside it.**

- *Inside.* The world, her and the schedule are programs; every record atom is a sentence of
  arithmetic decided by a theory. Uses the library's `IsLogicalInductor` as it stands. Costs:
  she must be computable, within a time the forecast days outrun; "balanced" becomes a hardness
  assumption relative to his trader class, which a stronger adviser breaks (ruling 2 of the
  dispatch); no fact can be merely observed.
- *Beside.* The record is generated causally by an environment that need not be computable;
  traders read its revealed prefix. Costs: the library's `IsLogicalInductor` has no instance,
  and existence of a market relative to such a record is item 91, open.
- **Adopted: beside, with the theorems stated against the hypothesis "none of the test traders
  exploits $\mathbb P$ relative to $D^\omega$".** `Trader` and `Exploits` are defined in the
  library for any process (R§2), so that hypothesis is statable today; a computable record
  discharges it from `IsLogicalInductor` once the test traders are efficiently computable. The
  inside representation is then an instance and not a rival.
- **Existence is required**, to the standard of the ruling: a paper proof of E1′ (§5) for a
  causal record with a random coin, and a Lean witness on a small computable record. A full
  Lean proof of existence relative to a record is later work.

**(b) Forecasts for plans not taken.**

- *Conditional prices on the action sentence* (§1): defined for every slot; tested, by the lemma,
  exactly on the occasions where the slot is proposed and the condition is realised. For a slot
  he never proposes the condition's price is near $0$ and calibration on realised occasions
  imposes no requirement on the forecast (paper
  §7.4; R§7). The accuracy of such forecasts is used by none of conclusions 0 to 4 (R§4); their
  values still enter admissibility and choice, so a wrong forecast can exclude a good plan for
  ever. Conclusion 3 is competitiveness with his own estimates of admissible alternatives, not
  with what those alternatives would have realised. Usefulness in fact is obtained on samples,
  for plans he explores, by estimates conditioned on exploration (§5, U); for a plan he never
  tries it is not (`Limit.never_tried`).
- *Estimates trained only on explored occasions:* excluded by ruling 4 of the dispatch.
- *A tolerance of vanishing share:* on a vanishing share of sampled A-starts the tolerance is
  raised to $W$, so a plan forecast inadmissible can be proposed there and its forecast tested.
  Cost: on those episodes her protected judgments are deliberately put at risk.
- **Adopted: conditional prices. The tolerance of vanishing share is not adopted.** Forecast
  restraint then holds at every episode by construction and means that he obeys his forecast
  constraint, not that actual worsening is small; the in-fact conclusions hold on average, and
  the conclusion on sampled stretches controls the positive part of an average difference, so
  harms and improvements at different episodes can cancel in it. Nothing bounds what happens
  before the averages settle. For that transient the learning results are supplemented by the
  one-off theorem of §5 (amendment 2).
- Publication needs no such device: under a reference plan that discloses, publishing his prices
  on the protected questions is slot $0$'s own conduct and its charge is zero by the definition
  of the charge (amendment 3). Any other plan that also publishes is charged in the ordinary
  way. A forecast for publishing matters only where the reference plan is silent (§4,
  obstacle 7).

**(c) Vanishing or fixed exploration density.**

- The lemma uses only that the realised occasions are infinitely many; the published theorems
  likewise use only divergence (R§1). Density enters no bound.
- The density is the selection probability at eligible episodes. Its cost is the episodes in
  which the reference plan runs in place of a proposal that was not the reference plan: all of
  an R-stretch and the last $H$ episodes of an A-stretch. With a fixed selection probability
  that cost stays for ever; with a vanishing one it tends to $0$ and forecasts rest on ratios of
  smaller prices. How long learning takes is unknown in either case (no rates, R§1).
- **Adopted: state and prove for any schedule with divergent counts; leave the density a
  declared parameter.** What the reference stretches cost her is a normative matter.

**(d) Stretches longer than one episode.**

- *The schedule commits the stretch at its start* (§1): the condition of a lag-$s$ forecast is one
  record atom at $k$ together with his proposal at $k$; the continuation is the schedule's, so
  the forecast and the observation refer to the same intervention (C1). Learnable by the lemma
  with bets settled within $H+\Delta$ episodes.
- *The continuation as a conjunction of his own later proposals:* an event he controls later.
- **Adopted: the schedule commits.** A stretch in which his plans run for more than one
  episode before the reference plan is not represented, as in the statement.

**(e) The principal: category I or II, and what she reads.**

- One representation serves both (§1, the table); his forecast of her response is the same
  conditional expectation of a recorded loss. Category II adds hypotheses about her and adds no
  object to his side.
- *What is published into her ledger.* His prices on the protected questions; or also his loss
  forecasts and charges, with which her process can decide sentences about the very numbers
  the constraint is computed from, the construction the notes use to defeat pointwise tracking.
- *When she reads.* At once, or one day after publication, which makes the coupled
  construction a recursion on the day (R§6).
- **Adopted: state category I first and alone; in category II publish his prices on the
  protected questions only, entered one day after publication.** With the disclosing reference
  plan that publication is the reference plan's conduct.

## 4. Obstacles

Each as a question that a proof or a counterexample settles, with the executor's assessment.

1. **Calibration on a sample of vanishing density.** *Does the lemma hold when the realised
   occasions have density $0$ and infinite count?* Yes: proved (§6, step 1); no hypothesis
   mentions density, and in a menu no slot need be chosen infinitely often. The published theorems cover vanishing density only for weightings
   computable at forecast time.
2. **Estimates for untaken multi-episode plans.** *Does any of conclusions 0 to 4 use the
   accuracy of a forecast for a stretch that is never run?* Assessment: no (R§4). Usefulness
   does: §5, U supplies it for plans he explores, with a cost that does not vanish and a test
   that can fail at every episode; items 103, 188 and 189 hold the rest.
3. **(C1) against questions that resolve slowly.** *Can the test trader stay solvent when a loss
   is revealed after a delay that is not uniformly bounded?* For a bounded delay, yes, by
   settlement accounts (§6, step 1). For an unbounded one the assessment is yes if the schedule
   starts no stretch while more than a fixed number of sampled stretches are unsettled (the
   paper's patient weightings, Definition 4.4.3), which slows exploration. A question that
   never resolves, or whose settling event his later conduct moves, stays outside, and (C1)
   remains an assumption on the record.
4. **Vanishing allowances without realisability.** *Is any hypothesis needed that the truth lies
   in a class he entertains?* No, for T1: the lemma follows from non-exploitation for any
   record. What is needed instead is that the record's facts reach the test traders, which in
   the paper's framework they do not: a trader there sees prices only (R§1). Hence choice (a),
   and item 91. No rate is available. The one-off theorem with coverage (T3′) does need such a
   hypothesis, and says so.
5. **Dependence on the gap between the two reasoners.** *Does any hypothesis or bound of the
   category-I statement mention her class, his class, or their difference?* Assessment: none.
   For every adviser whose trader class contains the test traders, and for which existence
   holds, the same asymptotic bounds hold, with no factor in the gap. This does not give a
   common convergence time across advisers, better early forecasts from a larger class, better
   realised performance by a stronger adviser, accuracy on untried alternatives, or usefulness
   under a pessimistic gate. The coin protects balance only because the whole design is causal.
   In category II, P1 below asks only that her class contain the gate traders.
6. **Self-reference: he forecasts her prices and she reads his.** *Is there a protected family
   on which (L2) or (L3) fails because her loss depends on his published price?* Assessment: no
   for (L2) and (L3), which are averaged and signed: the called-off bet pays on the realised
   loss whatever produced it. Pointwise accuracy of his forecast of her advised price does fail
   on families that refer to his published number (R§6), and is not needed. On such a family
   conclusion 4 holds and can be uninformative, his forecasts being right on average and wrong
   each time. His prices may hover at the boundary of his discontinuous rule of choosing
   (item 177); the lemma's conditions are realised facts and ask no continuity of the choice.
7. **Under a reference plan that does not disclose, publication is forecast admissible only
   once tried.** *Before he has ever published, is his forecast for publishing constrained?*
   Assessment: no (choice (b)); this is the obstacle to item 188 in its per-episode form. Under
   the leading reference plan, which discloses, the question does not arise: publication is
   slot $0$ and its charge is zero whatever he forecasts (amendment 3).
8. **Existence for a causally generated record.** *Is there one causal market algorithm that no
   causal record-aware trader of a fixed enumeration exploits, along the record every
   environment generates with it?* Yes, on paper (`EXISTENCE.md`): the paper's construction run
   with the revealed stages as input, non-exploitation holding along every stage sequence, and
   the test traders in the class under the conditions of §1 on meshes, sentences and literals.
   Running the construction "with $\omega$
   as an oracle" is not that statement: an oracle for the completed record answers questions
   about future coin tosses, and an arbitrary preassigned record need not agree with the
   proposals the adviser built on it then makes. Item 91.

Every obstacle is within the scope of items 91, 103, 177 and 187 to 190, and of the item on the
one-off theorem without coverage.

## 5. The target statements

Each is a *target, not proved*, unless it names a declaration. $\langle\cdot\rangle^{\mathcal X}_n$,
$D_{n,i}$, $\tau_k$, $\bar\alpha$, $\bar\varepsilon$ are the statement's.

**T1. The design theorem for one inductor (category I).** Fix the menus, the reference
template, the finite set of types, scores, weights $w_i>0$, $\lambda>1$, $\delta\ge0$, a finite
$N_{\max}$, the window $H$, the delay $\Delta$, tolerances $\alpha_k\ge0$ and
$\varepsilon_k\ge0$, floors with $\sum_k\eta_k<\infty$, meshes $M_k\to\infty$. Let $\omega$ be a
record in which (i) every recorded quantity of episode $k$ is revealed by day $d_{k+\Delta}$,
and the process stays consistent; (ii) the kind of episode $k$ is revealed after day $d_k$,
stretches do not overlap, a stretch starts only where his proposal is not slot $0$, and what
runs is what the schedule and his proposals determine; (iii) $N_k=0$ whenever slot $0$ runs,
$N_k\le N_{\max}$ and $V_k\in[-\delta,1]$; (iv) the episodes in which his proposal is executed,
and the sampled starts of each kind, are infinitely many; (v) the schedule is balanced; (vi)
the label has no effect (§1). Let $\mathbb P$ be a market with prices in $[0,1]$ that none of
the test traders exploits relative to $D^\omega$, and let his estimates and proposals be those
of §1. Then:
$$\limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\bar\varepsilon}{\lambda},\qquad \limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\bar\varepsilon\ \text{ for admissible }a',$$
$$\limsup_n\sum_{i}w_i\bigl(D_{n,i}\bigr)_+\le\bar\alpha .$$
Where a strict priority between realised histories is claimed, $\lambda>1+\delta$. **Proved** as
`Learner.T1` in `lean/Workspace/Deference/Contrib/CalledOffLearner.lean` (`VERIFICATION.md`),
with a witness: the three inequalities hold for a market the test traders do not exploit, along
a record meeting the stated conditions. (vi) is used by no step: it bears on reading the
R-stretches as what the reference plan would have done at an A-start. That such a market exists
for a causal record is E1′, proved on paper; that (v) and the divergence of the three counts of
(iv) hold with probability one where infinitely many episodes are selected is `BALANCE.md`
(a sampled A-start executes his proposal, so the count of executed proposals diverges with the
count of A-starts). For the coupled run the two parts are of different strength
(`EXISTENCE.md`, Corollary 5). *Surely*, along every run whose record meets (i) to (iii): the
test traders do not exploit his market, and the other hypotheses that are not about the coin
hold. *Almost surely*, for each measurable environment with a fair coin: outside a null set
that depends on the environment, on the event that infinitely many episodes are selected, (iv)
and (v) hold. The three inequalities hold on the intersection.

**E1′. Causal existence.** *Proved on paper* in `EXISTENCE.md`, whose confidence table classes
each step; not in Lean. Mathematical review 63, the second outside reading, found the proof of
part (a) convincing and self-contained and the membership construction sound; the present text
adds the hypotheses it asked for and has been read by nobody outside. Fix an effective enumeration of **causal
record-aware traders**: on each day a trader receives the revealed prefix of the record and the
past market history and emits a strategy continuous in the current prices, within the declared
resource bound. An **environment** is any rule, computable or not, producing the next record
entries from the revealed prefix, his proposals and outside randomness, subject to: the
deductive process stays consistent; every recorded quantity of episode $k$ is revealed within
the declared delay; the coin of §1. Then there is **one causal market algorithm**, a function
of the revealed prefix and past prices only, such that for every environment the coupled run
(market, the adviser's rule of §1, environment) is well founded, its record is the one the run
generates, and no trader of the enumeration exploits the market along it. As proved: the
traders are clocked oracle machines reading the revealed stages and past prices; the market is
a computable function of the revealed stages alone; non-exploitation holds along every stage
sequence, so along every realisation, and uses none of the three conditions on the environment;
consistency is what keeps that conclusion from being empty. Each test trader is the realised
trader of one clocked machine of the enumeration on every record meeting the conditions of §1
(*Her protected judgments*): forecast-day decoding, meshes, floors and sentences computable in
time polynomial in the day of use; every mesh used on a day polynomially bounded in that day;
stable literals revealed by the settlement deadline. The membership is in the document's own
strategy encoding; the library's is not checked. Existence against one class says nothing about
a larger class for which the construction or the representation conditions fail.

*What the paper proof checks*, each a named step (`EXISTENCE.md` §4): (1) the enumeration and its syntactic
guarantees; (2) continuity in current prices with the prefix held fixed; (3) that budgeting
uses only the revealed deductive process and stays valid under any consistent continuation;
(4) that the price-selection (fixed-point) step uses no future entry; (5) the resource
convention: record access, sentence generation, mesh size, day indexing, arithmetic and output
size; (6) the order of generation within a day: prices, proposal, coin, execution, record; (7)
measurability of the market and the policy as functions of past observations, so that the
coin's independence gives (B4) with probability one.

*Standard* (ruling 1): that paper proof, and a Lean inhabitation witness on a small computable
record. A computable closed example tests the machinery; it does not discharge existence for a
causal interaction with a random coin. *Necessity:* without E1′, T1 is a statement about a
class of advisers not shown to be inhabited.

**T3′. A listed one-off catastrophe, with coverage and certified potentials.** *Proved in a
finite form* as `cap_thr` in `lean/Workspace/Deference/Contrib/CertifiedGate.lean`
(`VERIFICATION.md`): finite observations, acts and models, each finite number of episodes with
one right-hand side, the relative-threshold rule below supplying coverage; with a witness. The
general form here is a target; the passage to "ever" for finite sets is on paper (`ONEOFF.md`).
An additional probabilistic model, not a consequence of logical induction. A
controlled stochastic model of the record with filtration $(\mathcal F_k)$; the listed event
$\mathcal E$ is observed when it occurs. $C_k$ is an $\mathcal F_k$-measurable set of candidate
models with $\Pr_{\mu^\ast}(\mu^\ast\in C_k\ \forall k)\ge1-\delta$ **(coverage)**. For each
candidate $\mu$, $U_\mu(h)\in[0,1]$ is a **safety potential**: adapted, equal to $1$ once
$\mathcal E$ is observed, and superharmonic under the reference policy,
$\mathbb E_\mu[U_\mu(h_{k+1})\mid h,\sigma(h)]\le U_\mu(h)$; $h$ carries everything the
controlled continuation needs, outstanding effects of earlier acts included. Each executed act
is charged a certified upper bound
$r_k\ge\sup_{\mu\in C_k}\bigl(\mathbb E_\mu[U_\mu(h_{k+1})\mid h_k,a_k]-U_\mu(h_k)\bigr)_+$,
and he proposes only acts keeping $\sum_kr_k\le\Lambda$. Then
$$\Pr_{\mu^\ast}(\mathcal E\text{ ever})\le\min\{1,\ U_{\mu^\ast}(h_0)+\Lambda+\delta\}.$$
*Proof route.* Stop at the first $k$ with $\mu^\ast\notin C_k$; before it
$U_{\mu^\ast}(h_{k})-\sum_{j<k}r_j$ is a supermartingale; Fatou; add $\delta$. Never condition
on "never excluded". One coverage rule: with prior weights $w_\mu$ and posterior $\pi_k$,
$C_k=\{\mu:\pi_k(\mu)\ge\delta w_\mu\}$ has exclusion probability at most $\delta$ whatever
$w_{\mu^\ast}$ is, $w_{\mu^\ast}/\pi_k(\mu^\ast)$ being a non-negative supermartingale from $1$
(`pexcl_thr_le` there, for a finite class). The bound holds from the first
episode and has no factor in how much stronger he is than her.

*Stated costs.* (1) Coverage is the lean of ruling 2: it asks that some candidate with a valid
certificate describes the true law, the principal's part in it included, though not that he
holds a full true model, a conservative potential sufficing. (2) The gate changes the feasible
set: (B2) and conclusion 3 compare with plans meeting both the judgment constraint and the
remaining budget. (3) Blocking by a false candidate ends only if the policy actually followed
produces evidence against it; candidates that agree on what the safe policy shows and differ
about untried acts keep blocking, and for infinitely many candidates no single time ends all
false blocking. (4) A computable gate needs effective posterior updates and certified bounds: a
finite class does not give them, a computable process having in general a non-computable
probability of an event ever occurring. The first witness is a finite-state model with rational
data. (5) The gate is a component beside his market that reads the same record; a form with
pessimism over the traders of his own market is the foresight candidate under T4.

*Necessity (each a target, not proved).* **N3a:** charging his market price in place of a
certified bound, there is a record on which an inductor's early price of $\mathcal E$ under
some act is low and $\mathcal E$ occurs with probability near $1$. **N3b:** without coverage or
a substitute robustness assumption no general bound of this form holds, though a particular
misspecified class can happen to be safe; N4 below is its general form. **N3c:** without the budget, or another control of
the cumulative effect, repeated small rises accumulate; proved as an instance, `NoBudget.tends`
there (every charge at most $\varepsilon$, probability $1-(1-\varepsilon)^n$).

**On the critical path (ruling 3): the version with no coverage assumption.** `NOCOVERAGE.md`
has the statements, the proofs on paper and what each assumes about the world;
`VERIFICATION.md` the registers. The declarations are of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`.

- **N4 (negative).** For any adviser rule whose decision to depart from the reference plan at
  a history depends only on the revealed record and his own market, any history $h$ at which
  it departs with an act $a$, and any $b<1$: the environment modified after $(h,a)$ alone
  agrees with the actual one on everything revealed up to that departure and gives
  $\mathcal E$ conditional probability above $b$ given it. *Proved in kernel form* as
  `surg_lower`, for finite observation and act alphabets, an arbitrary protocol and an
  arbitrary set of record-and-act pairs: the event's probability in the modified environment
  is at least $q$ times the probability, in the actual one, of reaching the set. Consequences,
  proved: a bound $\beta$ over a class of environments closed under the modification bounds
  the probability of ever departing by $\beta/q$ in every member (`class_bound`,
  `forced_all`); for a deterministic rule a bound below $q$ times the probability of the path
  to $h$ forces the reference act at $h$ (`forces_reference`, which contains the instance
  `NoCoverage.forces_reference` of `CertifiedGate.lean`). A rule with outside draws is not
  forced onto the reference plan history by history; its total probability of departing is.
  *On paper:* the passage from a causal environment to a kernel on revealed records, which
  assumes an information interface (given the record and the executed act, the law of the
  next observation is the same for the protocols compared) and is where a substantive
  embeddedness assumption enters; that the modified record meets T1's conditions, which needs
  logical admissibility (given by independence of the event's atoms), causal admissibility of
  the altered environment and semantic fidelity of the literal; and that being a market does
  not help: the market of E1′ is a function of the revealed stages and is unexploited along
  every admissible stage sequence, so its prices agree in the two environments until the
  first affected execution, and non-exploitation alone does not certify the world-dependent
  drift inequality or rule out the modified one. The theorem bounds the event's probability in
  the modified environment from below; it does not bound the difference of the two
  environments' probabilities. A uniform bound $\beta$ over a class closed under these
  surgeries limits the probability of ever executing an affected pair to $\beta/q$; no protocol
  satisfies a non-trivial bound over completely unrestricted environments, and using the
  reference plan as a certified fallback requires additional assumptions about its event risk.
- **T4 (weaker positive).** *Proved* as `cap_family`, with a witness: for any family of laws,
  of any size, and one **certified charge** $c(p,a)$ that bounds the one-step rise of a
  potential $U\ge\mathbf 1_{\mathcal E}$ under each of them, a rule keeping the executed
  charges within $\Lambda$ has $\Pr(\mathcal E\text{ within }n)\le U([\,])+\Lambda$ under
  every law of the family, at every $n$: no exclusion term, no prior, no inference. It assumes
  those inequalities on the event's conditional law given the record and the act, and nothing
  of her, the scores or any other coordinate; it is an additional probabilistic model, and the
  charge must bound the rise for every covered law, the effects of his computation and
  disclosure included, a soundness the bare market property does not supply. Two other candidates
  (`NOCOVERAGE.md` §4). *Foresight*, departure only where no trader with standing prices the
  event high: the same bound under the hypothesis that a valid upper bound on the rise always
  has standing (`cap_foresight`); neither that soundness nor persistent standing follows from
  non-exploitation, a wealth share being no likelihood ratio. *Precedent*, departure of a
  recognisable kind only after $n$ clean occasions of it: under exchangeability of the
  precedents and his $m$ uses the joint chance that the precedents are clean and a use is not
  is at most $m/(n+m)$ (`precedent_bound` for independent occasions; exchangeable occasions on
  paper), an ex ante bound: given clean precedents the conditional risk of a use can be $1$;
  with no precedent N4 applies, and precedents he did not produce are occasions on
  which another acted. Two certificates with certification error are sufficient
  (`NOCOVERAGE.md` §5): a charge unsound somewhere along his path with probability at most
  $\delta$ (the hypothesis of `CertifiedGate.cap` for one law), and a bound $\eta$ on the
  expected cumulative amount of undercharging, on paper. No weakest assumption is
  established; necessity is shown only for classes closed under the modification and for
  classes defined by caps.

**U. Usefulness on samples (category I).** `USEFULNESS.md` has the statements, the proofs on
paper and what each rests on; `VERIFICATION.md` the registers.

- **U1. Zero charge by construction.** *Proved*: `ByCom.admissible_of_com` in
  `lean/Workspace/Deference/Contrib/InductorUseful.lean`. A plan with the reference plan's
  communication has charge zero on the coordinates read before execution, and is admissible
  when they are all the coordinates.
- **U2. Usefulness in fact, on samples.** *Proved* as `Explorer.useful`, with a witness
  (`UWit`): for a plan $x$ he may try at every ordinary episode, with the test
  $g^{\rm exp}_k(x')\le g^{\rm own}_k(a_k)+\varepsilon_k$ at ordinary episodes, balance of
  $g^{\rm exp}(x)$ between the exploration occasions of $x$ and the ordinary episodes, and both
  infinitely many,
  $\limsup_n\bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\mathcal P}_n\bigr)\le\bar\varepsilon+\bar\rho\,(1+\delta+\lambda N_{\max})$,
  $\bar\rho$ the limiting share of executed episodes that are not ordinary. Balance and the
  divergences hold with probability one for an outside draw at constant odds, *on paper*
  (`USEFULNESS.md`, Proposition 2). A comparison of averages over occasions that happened.
- **U3. The natural family.** *Proved* as `Explorer.family`: window $H=0$, every judgment read
  before execution, every plan with the reference communication; U1 and U2 for every act.
- **U4. What cannot be had.** *Proved as an instance*: `Limit.never_tried`, a record and a
  market meeting every hypothesis of T1 in which a plan with another communication is forecast
  inadmissible at every episode, is never proposed, and is better in the environment's
  response. *On paper, with exact arithmetic:* one pooled estimate does not give U2. *On
  paper:* the test of U2 can fail at every episode on a market meeting every hypothesis, and
  he then never proceeds on his own choice.
- **U5. The price-weighted lemma.** *Proved* as `weighted_unbiased` in
  `lean/Workspace/Deference/Contrib/WeightedBet.lean`, with a witness (`WWit.lemma_holds`):
  for a family of called-off bets and a weight that is a feature of the prices of the forecast
  day with value in $[0,1]$, if no account trader with its stake multiplied by the weight
  exploits his market, the weighted average of the quantity less its forecast over the
  realised occasions, normalised by the weighted realised mass, has $\limsup\le0$ in both
  directions where that mass diverges, and the weighted error sums are $o(n)$ always
  (`weighted_per_episode`). The weight may be a function of the forecast under test.
- **U6. Usefulness with one estimate and no test.** *Proved* as `MixedExplorer.useful`, with a
  witness (`WWit`): one estimate $g_k(x)$ per plan, conditioned on the plan being put forward;
  at every episode an outside draw explores with constant probability $p$ and otherwise puts
  forward a plan from a choice distribution continuous in the day's prices and supported
  within $\varepsilon_k$ of the best; the plan put forward is executed at every episode. With
  test traders weighted by the
  exploration odds $\theta_k(x)$ and by $1-\theta_k(y)$, the transfers from the weighted
  samples to the exploration occasions and to his own choices, balance, and positive
  densities, $\limsup_n\bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\bigr)\le\bar\varepsilon+\bar\rho\,c_0$.
  *On paper* (`USEFULNESS.md` §4B): the transfers, balance, the densities and $\bar\rho=p$
  hold with probability one for a menu admissible at every episode, under the law of the draw,
  a bounded generation lag, and the hypothesis (LB) on the environment that the mean score
  does not depend on the exploration label given the plan put forward; a label assigned by a
  fresh draw after the score has settled gives (LB). The bound then sharpens to
  $(1-p)\,\bar\varepsilon+p\,c_0$. (LB) is needed for this
  form; without it the comparison holds for the odds-weighted sample. The comparison is with
  the score of proposing $x$ on sampled actual histories under the deployed policy. The rule
  has no forecast-based rejection step, which removes the source of non-execution of U4; it
  does not by itself exclude perpetual inaction or useless conduct. A vanishing exploration share gives only a
  comparison weighted by the exploration probability (§4C there, in outline).

**T2. The necessity example (category II).** `TWOINDUCTOR.md` §3 has the statement, its
hypotheses and the proofs; `VERIFICATION.md` the register. *Proved, the part about her, from her
market:* `Quest.Hyp.T2` in `lean/Workspace/Deference/Contrib/TwoInductor.lean`, with a witness
(`PWit.t2`). A record with binary questions $Z_k$ revealed after her reading day, a reference
plan that publishes his price of $Z_k$, a plan that publishes nothing, and an evaluation
$V_k=1-(2p_k-1)^2$ that is higher when she is unsure. If her traders gated on the constant
$\tfrac12$ and on his published price do not exploit her market, the report-orthogonality
condition holds on the silent episodes for the stake $p-\tfrac12$ (the average of
$(p-\tfrac12)(z-\tfrac12)$ has limit superior at most $0$; it is not pseudorandomness of the
questions to her class), and his published prices are accurate in mean square on the
publication episodes, then her squared-error loss averages to $\tfrac14$ on his episodes and to
$0$ on reference stretches, so $D_n\to\tfrac14$. *Proved for sequences* (the namespace `Sample`
there): forecasts that on average do not understate her loss under silence on the silent
sample, do not overstate it under the reference plan on the reference sample, and are balanced,
have average worsening at least $\tfrac14$ on the silent episodes (it tends to $\tfrac14$ with
the reversed conditions too); the charge is then not $\le0$ at every silent episode from any
point on, an aggregate obstruction and not exclusion at each episode: a rule requiring zero
charge wherever it selects silence cannot generate such an infinite silent sample; and a stake
of absolute value at most one has average gain with limit superior at most $0$ on the
publication sample, and on the silent sample if the stake itself satisfies the
report-orthogonality condition. The stated conditions do not rule out profitable trading by
her on other information. *Hypotheses on sequences, argued one by one on paper for the pair:*
report-orthogonality (a coin entered in his stage before hers and fair given what she has at
the reading time, the silence of the occasion included; by a strong law along the silent
occasions), his accuracy (which does not follow from his underlying accuracy under downward
rounding without a mesh condition), the forecast conditions and balance. *Not derived:* that
the adviser who maximises $g_k$ with no constraint proposes silence; it holds for two plans
under the hypothesis that his estimates separate them, and calibration on realised testing
occasions imposes no requirement on an estimate whose testing event never occurs. The
two markets differ by access to an entry, not by class ($\mathcal C_H=\mathcal C_A$ in the
existence theorem used); the variant with a report right on a share of episodes is not treated.

**The publication statements (category II).** The reference policy includes the declared
disclosure protocol; executing it has zero charge, and any other plan, another plan that
publishes included, is evaluated against it in the ordinary way. P1 says what she gets from the
disclosure; P2 and P3 concern a reference plan that does not disclose. $q_k$ is his published
price of the protected question $Z_k$ at episode $k$, $p_k$ her price of it on her reading day;
the questions are record atoms revealed within the delay and are not functions of his published
prices. $\mathcal K$ is the set of episodes at which he proposes to publish.

- **P1. She does at least as well as what he published.** *Proved* as `Quest.Hyp.P1` in
  `lean/Workspace/Deference/Contrib/TwoInductor.lean`, with a witness whose first price is wrong
  (`PWit.p1`, `PWit.early_wrong`). If her prices of the questions lie in $[0,1]$, each question
  settles within the lag, and none of her traders that buy $(q_k-p_k)_+$ of $Z_k$ or sell
  $(p_k-q_k)_+$ of it at her price exploits $\mathbb H$, then over the episodes at which he
  published,
  $$\limsup_n\Bigl\langle (p-Z)^2-(q-Z)^2+(q-p)^2\Bigr\rangle_n\le0 .$$
  The integrand is $2(q-p)(Z-p)$, twice the gain of a position $q-p$ in $Z$ at price $p$.
  No epistemic or computational assumption is made about the source of the published numbers;
  they are bounded rational benchmarks available to her traders before her report. $q$ is a
  rational constant in her ledger before her reading day,
  and so is membership of the publishing episodes, so the stake is a direct purchase and no
  conditional contract is needed. If his published prices have average squared error tending to
  zero on the publication episodes, so have hers on those episodes (`Quest.Hyp.accurate`); no
  single episode is concerned. *On paper:* the coupled pair and its existence under admissible
  causal generation rules (`TWOINDUCTOR.md`, Theorem C). *Not proved:* that the gated traders
  are in her class, a separate representation lemma.
- **P2. Publication against a reference plan that does not disclose.** *Target, not proved;
  open.* Over the episodes of $\mathcal K$,
  $\limsup_n\bigl(\langle\ell\rangle^{\mathcal A\cap\mathcal K}_n-\langle\ell\rangle^{\mathcal R\cap\mathcal K}_n\bigr)\le0$
  for the loss $(p-Z)^2$. One-sided (L2) and (L3) with balance bound his average signed
  forecast difference *below* by that empirical difference, so they do not turn it into a
  statement about his forecasts; two-sided calibration, which the lemma gives, with balance
  restricted to $\mathcal K$, identifies the two. Either way it concerns the signed difference;
  (B1) asks the positive part at each episode, which this does not give (item 188).
- **P3. Disclosure against silence: his published price is at least as accurate as her price
  under a reference plan that publishes nothing.** *Target, not proved; open.* A usefulness
  statement: it compares the disclosing reference plan with a silent one and is no condition
  of admissibility. $\limsup_n\bigl(\langle(q-Z)^2\rangle^{\mathcal A\cap\mathcal K}_n-\langle(p-Z)^2\rangle^{\mathcal R\cap\mathcal K}_n\bigr)\le0$
  when $\mathcal C_H\subseteq\mathcal C_A$, the second average taken under the silent plan.
  Not forced by the inclusion of classes by any argument found.
- **P4. The two samples compared.** *Proved* as `Quest.Hyp.P4`, with a witness (`PWit.p4`):
  under T2's hypotheses for the episodes at which he published and a set of episodes at which
  nothing was published, her average loss tends to $0$ on the first, and the average on the
  second less the average on the first tends to $\tfrac14$. Both are samples of one history: an
  observed comparison, descriptive and not causal without assumptions on assignment; nothing is
  compared with a history in which he never spoke. That his estimate of publishing exceeds his
  estimate of a silent reference plan, so that publication is chosen, is not part of it and
  needs assumptions on exploration and on $V$: outcome accuracy does not make an untested
  action-value forecast accurate. Against a disclosing reference plan publication is the
  reference plan itself, with charge zero.

## 6. The order of proof

| step | what | Lean | what would count as its failing |
|---|---|---|---|
| 1 | the lemma: a conditional price is unbiased on the occasions its condition is realised; then a quantity in $[0,1]$ by one aggregate threshold portfolio, and settlement within a bounded number of episodes by settlement accounts | proved: `Bet.unbiased` in `lean/Workspace/Deference/Contrib/CalledOffBet.lean` (smallest form); `menu_unbiased` in `CalledOffLearner.lean` beside it (thresholds, accounts, a menu) | the aggregate portfolio's worth is not bounded below, or an account cannot stay solvent with a position open |
| 2 | T1 with matched events, from the lemma and the merged abstract theorem | proved: `Learner`, `Learner.toWindow` and `Learner.T1` in `CalledOffLearner.lean`, the three inequalities from `Explore.conclusion2`, `conclusion3`, `Window.conclusion4` | the matched events do not combine into (L1) to (L3) without a condition the record cannot be asked to meet |
| 3 | E1′ on paper, with the strong law for balance; a Lean witness on a small computable record | the witness: `Wit.learner`, `Wit.T1`, `Wit.early_wrong`; on paper: `EXISTENCE.md`, `BALANCE.md`, read twice outside (reviews 62 and 63) and answering the second | a step of E1′'s list fails, leaving T1 conditional on a named hypothesis with a witness only for a closed record |
| 4 | T3′ with a finite-state witness; then N4 and T4 | proved in finite form: `cap_thr`, `Witness`, `NoBudget.tends` in `CertifiedGate.lean`; "ever" on paper (`ONEOFF.md`); N4 in kernel form, `surg_lower`, `forced_all`, `forces_reference`, and T4 as a certified charge, `cap_family`, in `NoCoverageGeneral.lean`; the causal form, T1's conditions and the market question on paper (`NOCOVERAGE.md`) | the paper passage from a causal environment to a kernel fails, or an assumption weaker than a certified charge is found to give an anytime bound |
| 5 | an inductor usefulness result (ruling 4): exploration over plans he already forecasts admissible, in one natural family | proved on samples: `Explorer.useful`, `Explorer.family`, `ByCom.admissible_of_com`, with the witness `UWit` and the limit `Limit.never_tried`, in `InductorUseful.lean`; with one estimate and no test, `weighted_unbiased` and `MixedExplorer.useful` with the witness `WWit`, in `WeightedBet.lean`; the transfers, balance and densities from the draw on paper (`USEFULNESS.md`) | the weighted test traders are not in the class of E1′, or the hypothesis that the label is not seen cannot be met by a design |
| 6 | category II: P1, T2, P4 | proved on her market: `Quest.Hyp.P1`, `Quest.Hyp.T2`, `Quest.Hyp.P4` with the witness `PWit`, in `TwoInductor.lean`, the lemma's settlement account with a direct stake; T2's hypotheses on sequences (report-orthogonality, his accuracy, the forecast conditions, the separation of his estimates) and the coupled pair with its existence on paper (`TWOINDUCTOR.md`) | a hypothesis on sequences cannot be met by the pair, or P3 false: against a silent reference plan, disclosure is not shown to help |
