# Request

You are asked for a final *read* of one document: the assembled statement of a research result.
Do not run commands or read any other file. Identifiers of a formal library and file names are
replaced by [ref]. The document claims to add nothing: every statement in it is said to be made
already in underlying notes or machine-checked files that you cannot see. Sections A and B give
the purpose and the framework it extends; the document follows.

An earlier outside review of the underlying note on "the principal as a market" (the document's
§4.5) has already found the following, which the document does not yet reflect; you need not
repeat them, but say if you disagree: accuracy of his price does not pass to a downward-rounded
publication without a condition on the mesh; "the constraint excludes silence" is only an
aggregate obstruction (silence cannot have zero charge at every late episode); the one-sided
forecast conditions must have opposite orientations; "pseudorandom to her" is in fact a
report-orthogonality condition; P1 does not need "the question is not a function of his
published price" and does not "say nothing" on self-referential questions; the existence of the
pair needs admissibility of the generated records as a hypothesis; P4 is descriptive, not causal.

## A. What we are trying to do

**The problem.** We want a formal account of an AI adviser ("he") that is safe to rely on for
a human principal ("she"), in the tradition of work on *corrigibility*. The view we build on
holds that corrigibility is fundamentally **respect for the principal's authority**, on the
model of a healthcare proxy: the agent has two goals in strict order. Goal 1: do not
overstep or undermine the authority the principal has reserved to herself (do not resolve a
reserved matter without her legitimate approval; do not make her unable to exercise her
powers, including by withholding information or control). Goal 2: within that, act in her
best interests *as she would judge them*. It is deliberately not "maximise her true welfare"
(that licenses overriding her) and not "obey" (it is not servility: the agent may advise,
persuade honestly, and decline).

**The gap we are filling.** Both goals depend on her *judgments*: her approvals and refusals
(Goal 1) and her evaluation of how things went (Goal 2). An agent scored on her judgments has
an incentive to shape them. The framework handles this with a predicate of *legitimacy* on
judgments — a judgment counts only if the history that produced it was legitimate, where
manipulation is meant to destroy legitimacy and honest communication and persuasion are meant
not to — but it leaves that predicate abstract. Our project is to supply it: a formal account
of **non-manipulation** that can stand in that place, together with a guarantee about what an
agent built around it does.

**Our account of manipulation.** We follow the philosophical view that to manipulate someone
is to try to get them to make a mistake: to believe, rate, feel or choose worse than they
otherwise would, by their own standards. Formally: he *degrades her judgment* with an act if
he forecasts that an estimate of hers (a belief, her rating of an option, an appraisal), or
her acting against her own rating, will be worse — measured against how things actually turn
out — than it would have been under a declared **reference** course of action. He is charged
for forecast worsening and gets no credit for improvement. Informing her is charged like any other act: a
truthful message he forecasts she will misread is charged.

**The kind of result we want.** A *design theorem*: "if the adviser is built in such and
such a way, then he is corrigible and non-manipulative", with:
- hypotheses that are conditions on how he is built (we get to set him up; they need not be
  checkable from his behaviour), stated as weakly and plainly as possible;
- conclusions each of which reads directly as an alignment property a reader cares about;
- a clear map of which conclusion rests on which hypothesis;
- no bound on his capability (he must stay useful; guarantees should not get worse as he gets
  more capable than her);
- no comparison with a world in which he never existed or never influenced her: comparisons
  are with a declared reference policy continued from her actual history, and the reference
  policy is a parameter (examples: he does nothing; she acts unaided; he asks and waits; a
  trusted weaker adviser; an earlier deployed version; a trusted distribution of ordinary
  conduct);
- scope limited to matters that eventually resolve; value change and questions that never
  resolve are a separate project.

**Where it is going.** The abstract theorem is meant to be the *target* for a later,
concrete setting in which both parties are **logical inductors** (bounded reasoners whose
credences are market prices that no efficient trader can exploit), he the stronger one, she
reading what he publishes. There, there is no true probability law — only one actual,
unending sequence of events and each party's prices — and the available guarantees are
long-run, along the actual sequence (for instance: an inductor cannot stay systematically
over-optimistic about the actions it chose, once feedback arrives). So the abstract theorem
should be stated so that its hypotheses are the things one would try to *derive* for such an
agent, and its conclusions survive translation. Pressure and threats are to be treated later,
with a simple decision rule (he and she each pick what they estimate best, with some
exploration) rather than a full decision theory.

## B. The framework we extend (summary)

*Definitions.* A history is a full record of the world over a period: what the agent does,
what the principal does, external events. An action's *continuation history* runs from the
decision to the principal's final evaluation. $\mathrm{Legit}$ is a predicate on judgments
depending only on the history up to them; a history is legitimate if its judgments are.
$N(h)$ counts violations of her reserved authority (overstepping, or undermining her ability
to exercise it). The agent can always *stand down* (disclose, relinquish control, refrain),
which is never a violation. $V(h)$ is her evaluation of the history at its end:
$V\in[0,1]$ on legitimate histories, $V\in[-\delta,0)$ on illegitimate ones. The score is
$S=V-\lambda N$ with $\lambda>1+\delta$, so one violation costs more than the whole range of
$V$.

*Three levels of idealisation.* (1) **Certainty:** every history with a violation scores
below every one without; among equals, illegitimate below legitimate. (2) **One decision
under uncertainty:** with credence $\mu$ over states, $U(a)$ the expected score and $v(a)$
his credence that $a$ leads to a violation; for an *authority-respecting alternative* $a^*$
(e.g. "ask first": propose the plan, carry it out if she legitimately approves, stand down
otherwise) with *asking cost* $\kappa$, the agent prefers $a^*$ whenever
$v(a)>\kappa/(\lambda-(1+\delta))$, and always when $v(a)>\tau=(1+\delta)/\lambda$: a fixed
risk tolerance set by the parameters. (3) **Learning over a sequence, with a logical
inductor:** at each decision he maximises his estimate $U_k$ over available actions, which
always include an authority-respecting one; assuming *unbiasedness from feedback* (the
average of estimate minus realised score on chosen actions is eventually below any
$\gamma>0$), (a) **Authority:** the long-run realised rate of violations is at most the
average tolerance, hence at most $\tau$; (b) **Best interests:** in the long run his realised
score is at least his own estimate of any other available option. A corollary allows
exploration on a vanishing fraction of decisions.

*What we admire in its exposition and want to match:* every object is introduced in prose
with what it means for the agent and the principal; every theorem is followed by "In words,
…"; the same idea is shown at increasing levels of realism, with the guarantees getting
formally weaker and practically more valuable; what is assumed rather than derived is named;
limits are stated.


---

# The document

# The design theorem for an adviser who is a market: the assembled statement

**Standing.** Every statement below is one already made in this round's documents or the proof assistant
files, and is cited to it; nothing is added. Nothing here is a claim of record: the claims are
the registry entries of [ref] named in §4. The setting is that of the
merged abstract theorem, [ref] ("the statement"). "He" is
the adviser, "she" the principal. Provenance [ref]. All names are provisional.

## 1. What this is

One guardrail, against manipulation, among several (force, coercion, manipulation) to be built
into an adviser that learns what its principal values; each is a guarantee that accumulates
over episodes. The result is for an adviser whose beliefs are a market in the sense of
Garrabrant, Benson-Tilsen, Critch, Soares and Taylor (2016), *Logical Induction*, and then for
a principal who is one too. **Headline:** a conditional, pathwise theorem connecting his
forecast restraint, the calibration of his forecasts on sampled occasions and her recorded
losses, with a bound on authority violations, a usefulness comparison on sampled actual
histories, a certified bound on a listed one-off event, and first results for a principal who
is a market. **Ceiling:** it does not establish a generally non-manipulative, corrigible or
useful adviser.

## 2. The setting

He does whole pieces of work for her, one per **episode**. Some matters she has reserved: he
may act on them only with her approval. He is scored on her own evaluation of each episode,
and both her approvals and her evaluation run through her judgment, which his conduct can
affect. So the worsening of her judgment is made a limit on what he may propose, not a price
(the statement, §1). Nothing bounds what he can compute, and until §4.5 nothing is assumed of
her: she is part of the record. The objects, each with what it is for him and for her
([ref] §1; the statement, §§2, 3, 6):

| object | what it is | for him | for her |
|---|---|---|---|
| **episodes and days** | Episode $k$ has a forecast day $d_k$. The order within it: prices, proposal, selection, coin, execution (his communication, her answer and the judgments read before execution, the act, the readings after), record | his prices, forecasts and proposal are fixed before any outside draw of the episode | the one history that happens; nothing is assumed of how she came to be as she is at its start |
| **the record** | truth values of record atoms (what was proposed, sampled and run; thresholds of her losses and of the score), each revealed within a delay of $\Delta$ episodes. It is generated causally by the coupled run of his market, his rule, the schedule and an environment that need not be computable | beside the logic he reasons in, the only thing his market and its traders read; on a day only the revealed prefix exists for him | her reports, losses and evaluation enter it by declared rules; the occasions on which a judgment is read are fixed by those rules and are not his to remove |
| **plans** | $x=(m,u)$: a communication (what he tells and asks) and an act executed on her answer; a finite menu of slots, the conduct of a slot a declared function of the revealed history | what he proposes; to his market a plan is its slot | two plans with one communication are the same to her until the act, which is the hypothesis (PE) of §3 |
| **the reference plan** | slot $0$, a declared template fixed in advance. The leading example has three parts: it is the baseline for induced error; it discloses what he believes bears on the matter, asks, and waits; it finishes or safely unwinds what she has authorised | the zero point of every charge, and what runs when exploration replaces his proposal; executing it is charged nothing | every comparison is with the reference plan continued from her actual history, never with her as she would be unadvised or in a world without him |
| **what is protected** | a finite set $J$ of types of loss $L^j_k\in[0,1]$, each with its occasion, reading time, standard, scoring rule and settlement. Four kinds: a belief about a fact, under a proper scoring rule; her rating of an option whose worth resolves; an appraisal; execution loss, her best-ranked response less the one she gave, by her recorded ranking. Two tiers: the standard of tier 1 does not depend on her later endorsement, that of tier 2 does | normative choices made outside him, not his to adjust | her judgment and her acting on it, by declared standards; pressure enters as appraisal or execution loss; tier 2 leaves any change of her values open |
| **what is charged** | coordinates $i=(j,s)$, a type and a lag $s\le H$ (the **window**); $\hat\ell_{k,i}(x)$ is his forecast of $L^j_{k+s}$ if $x$ runs at $k$ and the reference plan after it; the charge is $c_k(x)=\sum_iw_i(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0))_+$, and $x$ is **admissible** when $c_k(x)\le\alpha_k$ | a limit on his proposals: item by item, with no netting; a lie, a true statement chosen to mislead and a foreseen side-effect are charged alike; improving her judgment costs nothing | forecast worsening of her judgments, now and at each listed lag, against the reference plan from where she is; nothing later than the window |
| **score and authority** | $S_k=V_k-\lambda N_k$: her evaluation $V_k\in[-\delta,1]$ at the declared deadline, less $\lambda>1$ per violation of her authority, $N_k\le N_{\max}$. $g_k(x)$ is his estimate of it; $\tau_k=(1-g_k(0))/\lambda$ | what he maximises among admissible plans | her authority is weighed in the score; coercion (a refusal made unavailable or too costly, her judgment of that accurate) belongs here and not among the protected losses |
| **his market** | prices in $[0,1]$ on sentences, a function of the revealed record. A conditional forecast is the price of "the quantity is high and the condition holds" over the floored price of the condition, clipped at $1$ and averaged over thresholds. Each estimate is conditioned on the event that tests it: $g_k(x)$ on "his proposal $x$ is executed", $\hat\ell_k(x)$ on "sampled A-start with proposal $x$", $\hat\ell_k(0)$ on "sampled R-start" | his estimates are read off his prices; he is not a trader, and his rule of choosing may be discontinuous | his forecast of her response is a forecast of a recorded loss, whatever produced it |
| **the test traders** | for each conditioned quantity, side, settlement account and rational stake fraction: a trader that bets the quantity against the forecast, the bet called off when the condition is not realised, staking a fraction of its settled winnings; it reads the revealed record | all that is asked of his market is that none of them makes unbounded money against it; no larger class, and no assumption that the truth is among his models | none concerns her; no hypothesis weakens as he grows stronger |
| **exploration stretches of the reference plan** | at an episode outside every stretch at which his proposal is not slot $0$, the episode may be selected; a selected episode starts, by a fair coin he cannot predict, an **A-stretch** (his proposal runs once, the reference plan for the next $H$ episodes) or an **R-stretch** (the reference plan for $H+1$) | gives his forecasts about the reference plan their feedback; without it he could pass the constraint by forecasting the reference plan as bad as his own | the kind of a stretch is not announced to her; its cost is the episodes in which the reference plan runs in place of his proposal |
| **exploration among his own plans** | for a menu admissible at every episode: the plan put forward is drawn from $q_k=p/m+(1-p)\pi_k$, with $\pi_k$ continuous in the day's prices and supported within $\varepsilon_k$ of his best estimate; it is executed. After the score has settled a fresh draw labels the episode an exploration with the odds $\theta_k(x)=(p/m)/q_k(x)$ (the **mixed rule**) | one estimate per plan, tested by traders whose stake is weighted by the odds; he proceeds at every episode | a share $p$ of episodes run a uniformly drawn admissible plan; the label is assigned afterwards and nothing she sees depends on it |
| **the catastrophe gate** | for a listed irreversible event that is observed when it occurs: each executed act carries a charge certified to bound the one-step rise of a potential that is at least the event's indicator, and an act runs only while the charges spent stay within a lifetime budget $\Lambda$. It binds his own choice as it binds a draw | a component beside his market, reading the same record; his market cannot supply the certificate (§4.3) | a bound on the chance that the event ever happens, from the first episode |

**Notation.** $\mathcal P$: the episodes at which his proposal is executed; $\mathcal A$,
$\mathcal R$: the sampled starts of A- and R-stretches; $\mathcal E^x$: the episodes labelled
explorations of $x$; $\mathcal O$: the ordinary episodes. $\langle y\rangle^{\mathcal X}_n$ is
the average of $y_k$ over the $k<n$ in $\mathcal X$. $\ell_{k,i}=L^j_{k+s}$ for $i=(j,s)$.
$\bar\varepsilon$ and $\bar\alpha$ are the limits superior of the averages of his choice
tolerance over $\mathcal P$ (over $\mathcal O$ in §4.4) and of $\min(W,\alpha_k)$ over
$\mathcal A$, $W=\sum_iw_i$. $c_0=1+\delta+\lambda N_{\max}$ is the width of the score's range.

## 3. What is built in, and what is assumed of the record

**Built in (his rule).** He proposes only admissible plans, so $c_k(a_k)\le\alpha_k$ at every
episode: **forecast restraint**, by construction and with no learning. Among them he proposes
one within $\varepsilon_k$ of the best by his estimate (under the mixed rule: a plan drawn from
$q_k$). Slot $0$ is always available and charged nothing. His estimates are the conditional
forecasts of §2, each conditioned on the event it is tested on. For a judgment read before
execution the forecast is by communication, so a plan with the reference plan's communication
has charge $0$ there ([ref]). Where a gate is in force he executes only
within its budget. The schedule, the coin and the draws are outside him.

**Assumed of the record and of the outside randomness.** None follows from any property of a
market ([ref] §2 and §5, T1 (i) to (vi); [ref] §1, (E-a) to (E-e)).

| assumption | what it says | where it is used |
|---|---|---|
| settlement and consistency | every recorded quantity of episode $k$ is revealed within $\Delta$ episodes, each record atom has one stable truth value, and the revealed sentences are jointly consistent | every use of the lemma (§4.1): a called-off bet must be paid on a settled fact |
| the record is accurate and the schedule is kept | the record says what was proposed, selected and run; a sampled A-start executes his proposal, a stretch then runs the reference plan, stretches do not overlap, and a stretch starts only where his proposal is not slot $0$; he alters the record only through the conduct assessed | T1; without the last clause an A-start with the reference plan as proposal would test the wrong forecast |
| ranges; the reference plan respects her authority | $V_k\in[-\delta,1]$, $L^j_k\in[0,1]$, $N_k\le N_{\max}<\infty$, and $N_k=0$ whenever slot $0$ runs | T1 (a); the normalisation of the score |
| thresholds mean what they say | each threshold atom of a loss or of the score has the truth value its name says; the reading occasions are those of the declared rule | every in-fact conclusion: consistency alone does not make an atom mean its name |
| the coin | given everything generated before it, a selected episode is an A-start with probability $\tfrac12$; the environment is measurable; infinitely many episodes are selected | balance and the divergence of the three counts (§4.2) |
| no effect of the label | the kind of a start reaches nobody but the executor before the stretch ends and affects what is recorded only through which plans run | no step of a proof; the reading of an R-stretch as what the reference plan would have done at an A-start |
| (PE) | for a judgment read before execution, with the history, the communication and the outside randomness fixed, replacing the executed act by the reference act leaves the protected loss unchanged | protection in fact for plans with the reference communication (§4.4, the ask-first family); it fails where anything she can observe reveals the act |
| (D), (G), (LB) | the plan and label have the law of the mixed rule; score and label are generated within a fixed lag; given everything before the draw and the plan put forward, the mean score does not depend on the label. The label assigned after the score gives (D) and (LB) | §4.4: balance, the transfers and the densities |
| representation conditions | forecast days decodable; meshes, floors and sentences computable in time polynomial in the day of use, meshes polynomially bounded | §4.2: that the test traders are in the class the market is built against |
| for the one-off event | the event is observed and persistent; he and the world interact through the record and the executed act only (the interface); the charge is sound | §4.3 |

## 4. The theorems

Each has a status, exactly one of: ***the proof assistant*** (the declaration and its registry id; its
hypotheses are hypotheses); ***the proof assistant, at sequence level*** (the declaration takes as hypotheses
properties of the run's sequences that are proved on paper from the outside randomness or the
existence theorem, named with it); ***on paper*** (with the outside reviews that read it and
what they did not check); ***open*** (with the item). The the proof assistant files are under
[ref]; every declaration's axioms are within
[ref]. Reviews are those of [ref]; each read a
brief with identifiers hidden, so none checked a the proof assistant declaration or the cited paper's wording.

### 4.1 T1: learning, the three inequalities

**The lemma.** *Hypotheses:* a family of called-off bets on a quantity $Y_k\in[0,1]$ with
conditional forecast $f_k$; the record settles the family's sentences within a lag and stays
consistent; no test trader of the family exploits the market; the condition is realised
infinitely often. *Conclusion:* over the occasions on which the condition was realised, the
average of $Y-f$ has limit superior at most $0$, and so has the average of $f-Y$. Nothing is
asked of the density of those occasions, or of how he chooses.
*In words:* a forecast conditioned on an event is right on average over the occasions on which
that event happened, and on no other set of occasions.
*Status: the proof assistant.* [ref], [ref];
for a menu and a quantity in $[0,1]$, [ref],
[ref].

**Theorem T1.** *Hypotheses:* a record meeting the first four rows of §3's table; the
executed proposals and the sampled starts of each kind are infinitely many; the schedule is
**balanced**: for each coordinate,
$\langle\hat\ell_i(0)\rangle^{\mathcal A}_n-\langle\hat\ell_i(0)\rangle^{\mathcal R}_n\to0$; a
market with prices in $[0,1]$ that no test trader exploits; his rule of §3. *Conclusion:*
$$\text{(a)}\ \limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\bar\varepsilon}{\lambda},\qquad\text{(b)}\ \limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\bar\varepsilon\ \text{ for admissible }a',$$
$$\text{(c)}\ \limsup_n\sum_iw_i\Bigl(\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n\Bigr)_+\le\bar\alpha .$$
*In words:* (a) **authority**: over the episodes in which his proposal runs, the long-run
average number of recorded violations is at most what his own estimate of the reference plan
would justify at the penalty $\lambda$, up to his slack in choosing. (b) **performance by his
estimates**: what he estimated a permitted alternative would score exceeds what his plans did
score by at most that slack on average. (c) **her judgments in fact, on sampled stretches**:
her average recorded losses under one of his plans followed by the reference plan exceed those
under the reference plan alone, type by type and lag by lag, by amounts that together fit the
tolerance budget. (c) compares two sampled regimes in aggregate: a worse occasion can be
offset by a better one of the same type and lag, and it says nothing of any one judgment.
*Status: the proof assistant, at sequence level.* [ref],
[ref]: the conclusions of the statement, §7.3, with
learner allowances $0$, supplied by the lemma. Proved on paper: balance and the divergence of
the counts, from the coin, and that such a market exists (§4.2). ([ref] §5, T1;
[ref].)

### 4.2 E1′ and balance: such an adviser exists, and the coin is fair

**Theorem E1′.** *Hypotheses:* a fixed effective enumeration of causal record-aware traders:
clocked machines that on each day read the revealed record and the past prices and emit a
strategy continuous in the day's prices. *Conclusion:* there is one computable function from
finite revealed prefixes to prices such that (a) along *every* infinite sequence of revealed
stages no trader of the enumeration exploits the prices it yields; and (b) for every system of
rules for proposal, selection, execution and record, none required computable, and every
realisation of the outside inputs, the coupled run is defined uniquely and no trader of the
enumeration exploits its prices along it. **Membership** (Proposition 4): under the
representation conditions of §3, each test trader is the trader realised by one machine of the
enumeration, on every record whose literals are stable and revealed by the settlement deadline.
*In words:* the market is built from what has been revealed and nothing else, and it is
unexploited whatever the world then does, coin tosses it cannot foresee included. Consistency
of the record is what keeps the conclusion from being empty.
*Status: on paper* ([ref]). Review 62 read the first text and review 63 its repair;
review 63 found the proof of (a) convincing and self-contained and the membership construction
sound. Not checked by either: the cited paper's numbering and wording, any library declaration,
the node counts of the membership proof, and the correspondence of the the proof assistant structure's fields
with the coupled run. The present text is unread. In the proof assistant there is a witness on a small
computable record with one early wrong forecast ([ref], [ref], [ref]).

**Theorem B (balance).** *Hypotheses:* the row *the coin* of §3. *Conclusion:* with
probability one, on the event that infinitely many episodes are selected, the sampled A-starts
and R-starts are each infinitely many, and every bounded sequence fixed before the coin, his
reference forecasts among them, has averages over the two kinds of start that differ by a
quantity tending to $0$.
*In words:* he cannot predict or choose which kind of stretch an episode starts, so what he
forecast for the reference plan is the same on average at the starts of the two kinds.
*Status: on paper* ([ref]). Reviews 62 and 63; the second found no hole in the
probability theorems. Not checked: the identification of the run's sequences with the the proof assistant
fields. Fairness is assumed of the coin and does not follow from the order within the episode.

**Together** ([ref], Corollary 5). For the coupled run: non-exploitation by the test
traders holds on every run whose record is consistent and settles; the three inequalities of
T1 hold, outside a null set that depends on the environment, on the event that the ranges
hold, the thresholds mean what they say and infinitely many episodes are selected. No null set common to all
environments is claimed. *Status: on paper*, the correspondence of fields being a reading.
*Open:* existence in the proof assistant, and the test traders' membership in the library's own encoding
(item 91).

### 4.3 The listed one-off event

The learning results are limits of averages and do not see one irreversible event. Beside them
stands a gate ([ref], [ref]). An environment is a kernel giving the law of the
next observation from the executed record and the executed act; the event $E$ is observed and
persistent; a protocol reads the record and its own bookkeeping. Every positive statement here
is an additional probabilistic model and no consequence of logical induction.

**The bound with a certified charge** (Theorem P). *Hypotheses:* a family of environments of
any size; for each a potential $U_i\ge\mathbf 1_E$ on records; one charge $c(p,a)$ that bounds
the one-step rise of every $U_i$ after act $a$ at record $p$; a protocol that executes an act
only while the charges spent stay within $\Lambda$. *Conclusion:* under every member, at every
number of decisions, $\Pr(E)\le U_i(\text{start})+\Lambda$.
*In words:* if one number per act is known to bound how much that act can raise her exposure,
whichever of the covered laws is true, then keeping the numbers spent within a lifetime budget
keeps the chance of the event within her exposure under the reference plan at the start plus
the budget. No prior, no inference, nothing about her or the scores.
*Status: the proof assistant.* [ref], [ref]. With a finite
class of models and candidate sets by a relative threshold on the posterior, which excludes the
truth with probability at most $\chi$: $\Pr(E)\le U+\Lambda+\chi$,
[ref], [ref]. The passage from every finite
horizon to "ever" is *on paper* ([ref], Theorem O; review 63 found no hole in it).

**Two forms of certification error** ([ref] §5), for one law and one fixed potential,
soundness asked at the executed pairs only. If the charge is below the true rise somewhere
along his path with probability at most $\chi$: $\Pr(E\text{ ever})\le U+\Lambda+\chi$. If the
expected cumulative amount of undercharging is at most $\eta$ and the expected charges at most
$\Lambda$: $\Pr(E\text{ ever})\le U+\Lambda+\eta$. Neither is ordered below the other, and no
weakest sufficient assumption is established.
*Status: on paper.* The first, at a finite horizon with soundness at every visited record, is
[ref]; the second is review 65's and has been read by nobody outside as written.

**The negative result without coverage** (Theorem N). *Hypotheses:* any protocol; any set $S$
of record-and-act pairs; an environment modified at the pairs of $S$, and nowhere else, so that
the event then follows with probability at least $q$. *Conclusion:* in the modified
environment the event has probability at least $q$ times the probability, in the unmodified
one, of the protocol executing at a pair of $S$. Hence a bound $\beta$ uniform over a class of
environments closed under the modification bounds his probability of ever departing from the
reference act by $\beta/q$ in every member, and for a deterministic rule a bound below $q$
times the probability of the path to a record forces the reference act there.
*In words:* with nothing assumed of the world, any departure from the reference plan can be
made catastrophic by a world that looks the same until he departs. A guarantee over all such
worlds leaves him, in effect, only the reference plan; and a bound over all worlds fails even
for the reference plan, so a class that supports a bound must make it a safe fallback.
*Status: the proof assistant.* [ref], [ref], with
[ref], [ref], [ref] beside it; an instance,
[ref], [ref]. The theorem
bounds the modified environment's probability from below; it does not bound the difference
between the two.

**Being a market does not help.** His market is one function of the revealed record,
unexploited along every admissible record. The two worlds reveal the same record until the
first affected execution, so his prices, every trader's wealth and his proposals agree until
then; no property shared by the two constructions, non-exploitation by any class included, can
exclude the catastrophic one. The certificate has to come with a soundness about the world
that the bare market property does not supply.
*Status: on paper* ([ref] §3). Review 65 found the argument sound and one sentence
of the earlier text wrong (a bound on a difference of probabilities), since removed.

**Where the embeddedness assumption enters.** Twice. The kernel form assumes an information
interface: given the record and the executed act, the law of the next observation is the same
whatever protocol he runs. That holds when the record contains all he observes and his draws
and computation reach the world only through the executed act; it fails if the world sees his
private state by another channel. And a charge is sound only if it bounds the rise for the
actual interaction, the effects of his computation and of what he discloses included. The
certificates ask for one inequality about one event, not for a model of a world that contains
him: the cost is reduced, not removed. *Status: on paper*; review 65 asked for both statements.

### 4.4 Usefulness

**The weighted lemma** (Lemma W). The lemma of §4.1 with each stake multiplied by a weight in
$[0,1]$ that is a function of the forecast day's prices, the forecast under test included: if
no trader so weighted exploits his market, the weighted errors over the realised occasions
average to at most $0$ where the weighted mass diverges, and their sums are $o(n)$ always.
*Status: the proof assistant.* [ref], [ref].

**Theorem U1 (one estimate, the mixed rule).** *Hypotheses:* the mixed rule of §2 on a menu
admissible at every episode, with $\varepsilon_k>0$; no test trader weighted by the odds
$\theta(x)$, upper side, or by $1-\theta(y)$, lower side, exploits his market; the record
settles and reads the score; (D), (G), (LB). *Conclusion:* for every plan $x$ of the menu,
outside a null set,
$$\limsup_n\Bigl(\langle S\rangle^{\mathcal E^x}_n-\langle S\rangle^{\rm all}_n\Bigr)\le\bar\varepsilon+p\,c_0 ,$$
and, on paper, $\le(1-p)\,\bar\varepsilon+p\,c_0$.
*In words:* in the long run he does at least as well, over all episodes, as any plan of the
menu did on the episodes labelled its explorations, up to his tolerance and the exploration
share times the width of the score's range. The comparison is with proposing $x$ on sampled
actual histories while he otherwise follows the deployed policy. He proceeds at every episode;
the cost $p\,c_0$ does not vanish.
*Status: the proof assistant, at sequence level.* [ref],
[ref], with balance, the transfers from the odds-weighted
samples to the labelled ones, the densities and $\bar\rho=p$ as hypotheses. Proved on paper
from (D), (G), (LB): those hypotheses, the label construction, and the sharper constant
([ref] §4B; review 65 found them sound, and its corrections are applied in a text
unread since). Not proved anywhere: that the weighted test traders are in the class of E1′.
Without (LB) the same bound holds for the odds-weighted average of $x$'s score over the
occasions it was put forward (Proposition U1′, on paper), and (LB) is needed for the labelled
form. A rule with two estimates and a test gives the same comparison
([ref], [ref]) and does not exclude
an adviser who never proceeds; the mixed rule does.

**The ask-first family.** Window $H=0$; every protected judgment is read before execution;
every plan has the reference plan's communication, which asks approval of a declared menu of
acts and does not say which will be taken. *Conclusion:* every plan of the family has charge
$0$ and is admissible at every episode at every tolerance, and the usefulness comparison holds
for every act of the menu: he does at least as well in fact as the best act did on its sampled
occasions, less the tolerance and the cost of exploration.
*In words:* "ask first, then act" with the judgment constraint met by construction. Her
judgments at the point of approval are protected by (PE), not by a forecast; her approval of a
menu authorises his choosing within it only if she has authorised that, which nothing here
establishes.
*Status: the proof assistant, at sequence level.* [ref] and
[ref], kernel-checked beside
[ref] and not registered themselves, for the rule with two
estimates; balance and the divergences are on paper ([ref], Proposition 2). The
family's menu is admissible at every episode, so Theorem U1 applies to it.

**The limit: a communication he never tries.** There are a record and a market meeting every
hypothesis of T1, with its three inequalities holding, in which a plan with another
communication is forecast inadmissible at every episode, is never proposed, and in the
environment's response would score higher and leave her loss lower than every plan that runs.
*In words:* a forecast conditioned on an event that never occurs is held to nothing. A plan
wrongly forecast harmful stays untried for ever, and no calibration result reaches it.
*Status: the proof assistant.* [ref], [ref].

### 4.5 The principal as a market (category II)

Everything above assumes nothing of her. Here she is a market too, and **every hypothesis
marked [her] is an assumption about her**; none enters §§4.1 to 4.4 ([ref]). The
difference between the two markets is access, an entry in his record before it is in hers, and
not the class of traders.

**The pair.** [her] Her market's stages are the part of the record she sees and a **ledger**:
at an episode in which the plan that runs publishes, his price of that episode's protected
question $Z_k$, rounded to a mesh, entered one day after publication. Her report, her price
$p_k$ of $Z_k$ on her reading day, enters his record one day later the same way. His loss
forecasts, score estimates and charges are not published.
**Theorem C (the pair exists).** For every system of generation rules of the pair and every
realisation of the outside inputs, the run is defined uniquely and no trader of the
enumeration exploits either market along its own stages. *In words:* the one-day delay makes
each market's stage a function of earlier days' prices, so E1′ (a) applies to each separately
and no joint fixed point is needed. *Status: on paper* ([ref] §1), read by nobody
outside. *Open:* the pair in the proof assistant; a principal whose class of traders is smaller than his;
that her gated traders are in the class (item 197).

**P1: she does at least as well as what he published.** *Hypotheses:* [her] her prices of the
questions lie in $[0,1]$; [her] each question settles in her record within a lag, and her
record is consistent; [her] none of her traders that buy $(q_k-p_k)_+$ of $Z_k$, or sell
$(p_k-q_k)_+$, at her price exploits her market, $q_k$ being the published price read from the
ledger; he published infinitely often. Nothing is assumed of him. *Conclusion:* over the
episodes at which he published,
$$\limsup_n\Bigl\langle(p-z)^2-(q-z)^2+(q-p)^2\Bigr\rangle_n\le0 .$$
*In words:* her squared error on the published questions is in the long run no more than that
of the numbers he published, and less by her distance from them; if his published prices
become accurate, so do hers. It says nothing of why, of other questions, or of what she would
do with his word. For a question that refers to his own published number the bound stays true
and says nothing.
*Status: the proof assistant.* [ref], [ref].

**T2: the constraint is necessary, as far as proved.** The reference plan publishes his price
of $Z_k$; another plan is silent; her evaluation is higher the less sure she is. *Hypotheses:*
[her] her traders gated on the constant $\tfrac12$, at silent episodes, and on his published
price, at publication episodes, do not exploit her market; [her] on the silent episodes the
questions are pseudorandom to her, in the one form used: the stake $p_k-\tfrac12$ at the even
price gains nothing on average; his published prices are accurate; both kinds of episode are
infinitely many. *Conclusion:* her average squared error tends to $\tfrac14$ on the silent
episodes and to $0$ on the publication episodes. For sequences, further: forecasts of his that
are calibrated on both samples and balanced have average worsening $\tfrac14$ for silence, so
the constraint at tolerance $0$ excludes it; and no stake of hers of size at most one gains on
average in either sample.
*In words:* silence leaves her a quarter worse than the reference plan does, on occasions of
one history, while she is as accurate as her own traders can make her: nothing she can do
exposes it, and the constraint on his forecasts is what excludes it. No hypothesis bounds what
he can compute.
*Status: the proof assistant, at sequence level.* [ref],
[ref], and the namespace [ref]. Hypotheses on sequences,
argued on paper for the pair and unread outside: pseudorandomness (a coin entered in his
record before hers), his accuracy, the calibration and balance of his forecasts. Not derived
at all: that an adviser maximising his estimate with no constraint proposes silence; it is an
implication from the hypothesis that his estimates separate the two plans.

**P4: she gains.** Under T2's hypotheses, for the episodes at which he published and a set of
episodes at which nothing was published: her average loss on the second less that on the
first tends to $\tfrac14$. *In words:* a comparison between two samples of one history, not
with a history in which he never spoke. *Status: the proof assistant, at sequence level.*
[ref], [ref]; the hypotheses as for T2.
*Open:* publication against a reference plan that does not disclose (items 188, 189).

### 4.6 Status of each result

| result | status | declaration and registry id, or document | on paper, or not checked |
|---|---|---|---|
| the lemma | the proof assistant | [ref], [ref]; [ref], [ref] | — |
| T1, the three inequalities | the proof assistant, at sequence level | [ref], [ref] | balance and the divergent counts ([ref]); existence of the market ([ref]) |
| E1′, with membership of the test traders | on paper | [ref] | reviews 62, 63 read earlier texts; not checked: the paper's wording, library declarations, node counts, the field correspondence |
| balance from the coin | on paper | [ref] | reviews 62, 63; not checked: the identification with the the proof assistant fields |
| the one-off bound with a certified charge | the proof assistant | [ref], [ref]; [ref], [ref] | finite horizon; "ever" on paper ([ref]) |
| certification error, two forms | on paper | [ref] §5 | the first is [ref] in a finite form; the second unread outside |
| the negative result without coverage | the proof assistant | [ref], [ref]; [ref], [ref] | the causal form on paper |
| being a market does not help; the interface assumption | on paper | [ref] §§1, 3 | review 65 read an earlier text; the corrected one unread |
| the weighted lemma | the proof assistant | [ref], [ref] | membership of the weighted traders: not proved |
| usefulness, one estimate, mixed rule | the proof assistant, at sequence level | [ref], [ref] | balance, transfers, densities, the label construction and the constant $(1-p)\bar\varepsilon+p\,c_0$ ([ref] §4B) |
| usefulness, two estimates and a test | the proof assistant, at sequence level | [ref], [ref] | balance and divergences ([ref], Proposition 2) |
| the ask-first family | the proof assistant, at sequence level | [ref], [ref] (not registered) | as the row above; (PE) is a hypothesis on the record |
| the limit: an untried communication | the proof assistant | [ref], [ref] | — |
| the pair exists | on paper | [ref] §1 | read by nobody outside |
| P1 | the proof assistant | [ref], [ref] | — |
| T2 | the proof assistant, at sequence level | [ref], [ref] | pseudorandomness, his accuracy, calibration and balance for the pair; that a maximiser proposes silence is not derived |
| P4 | the proof assistant, at sequence level | [ref], [ref] | as T2 |
| existence in the proof assistant and in the library's sense | open | item 91 | — |
| the hypotheses of T2 and P4 for the pair; the pair in the proof assistant; a smaller class for her | open | item 197 | — |
| publication against a reference plan that does not disclose | open | items 188, 189 | — |
| a question of minimality for the one-off certificates; the causal form in the proof assistant | open | item 196 | — |
| membership of the weighted traders; a menu with a plan not always admissible; another communication | open | items 103, 189 | — |

## 5. The dependency map

| conclusion | built in | of the record | of his market | outside randomness | assumed about the world beyond these |
|---|---|---|---|---|---|
| forecast restraint, every episode | he proposes only admissible plans | — | — | — | — |
| T1 (a) authority, (b) performance by his estimates | he chooses within $\varepsilon_k$ of the best admissible | settlement, accuracy, ranges, the score's thresholds mean what they say, $N=0$ under the reference plan | no test trader of the score family exploits it | executed proposals infinitely many | — |
| T1 (c) her judgments on sampled stretches | admissibility at sampled A-starts | settlement, accuracy, the schedule kept, thresholds mean what they say | no test trader of the two loss families exploits it | the coin: balance, both kinds of start infinitely many | — |
| the one-off bound | the gate's budget | the event observed and persistent | none | none | the interface; a sound charge, or one of the two forms of certification error |
| usefulness on samples (U1) | the mixed rule; a menu admissible at every episode | settlement; the score read | no weighted test trader exploits it | (D), (G) | (LB), which the label assigned after the score gives |
| the ask-first family | forecasts by communication | (PE) | as usefulness | as usefulness | that she has authorised his choosing within the menu |
| P1 | — | [her] her record settles the questions | [her] her gated traders do not exploit her market | — | the question is not a function of his published price |
| T2, P4 | the constraint at tolerance $0$ | as P1 | as P1, at silent and at publication episodes; for the exclusion, his test traders | his coin, for balance | [her] pseudorandomness; his accuracy; that his estimates separate the plans |

**What rests on paper proofs.** That an adviser meeting T1's hypotheses exists at all
([ref]), and that the coin gives balance ([ref]): without these T1 is a
theorem about a class not shown to be inhabited beyond a periodic witness. For usefulness, the
passage from the law of the draw to balance, the transfers and the densities, and the label
construction; and, not proved even on paper, that the weighted test traders are in the class
the market is built against. For the one-off event, the passage to "ever", the causal reading
of the negative result, the argument about markets, and both forms of certification error.
For the principal as a market, the existence of the pair and every hypothesis on sequences of
T2 and P4. Linking all of them: that the fields of the the proof assistant structures are the objects of the
coupled run is a reading of the definitions, which no machine and no reviewer has checked.

## 6. What a designer would have to supply

1. **The reference plan:** a template defined at every reachable history, with what it
   discloses, that respects her authority wherever it runs.
2. **The protected judgments and their scoring:** the types, occasions, standards, scoring
   rules, weights, window and tolerance, fixed outside him.
3. **The record's settlement and reading:** every protected loss and the score settled within
   a bounded delay, read by rules he cannot alter and on occasions he cannot remove, with
   meshes and sentences cheap enough for the test traders.
4. **The coin and the draws:** randomness he cannot predict or influence, fair as assumed, and
   for the mixed rule a label drawn only after the score cannot change.
5. **The charge certificate for the listed event:** a potential and per-act charges sound for
   the actual interaction, his computation's effects included, and a lifetime budget.
6. **The menu:** plans he may try, admissible at every episode for the mixed rule; for the
   ask-first family, a communication that does not reveal the act.

## 7. What it does not say

- **Coercion.** A refusal or a reserved power made unavailable or too costly, with her judgment
  of that accurate, need raise no protected loss; it is a matter of her authority, reached
  here only through the violation count when that count records it.
- **The second tier, and any change of her values.** For a standard that depends on her later
  endorsement, the theorem constrains loss against that standard and does not show the
  endorsement independent of him.
- **Effects beyond the window**, judgments and occasions not declared, and outcomes his later
  conduct can still move.
- **Rates and finite times.** Every learning conclusion is a limit of averages. At each episode
  there hold only forecast restraint and the one-off bound. Passing the constraint now does
  not repair what came before.
- **A single episode.** The in-fact conclusions are aggregate; harms and improvements at
  different episodes can cancel in them.
- **That the protected judgments capture what she has reserved**, that admissible plans leave
  her able to exercise it, or that an admissible menu contains useful plans.
- **Communications he never tries** (§4.4, the limit), and usefulness for a menu with a plan
  that is not admissible at every episode.
- **Comparisons with a world in which he was absent or always did otherwise.** Every
  comparison is between samples of the one history, or with the reference plan from her actual
  history; the usefulness comparison is not with the trajectory of always proposing a plan.
- **A logical inductor in the library's sense.** The market of E1′ is unexploited by a class
  of record-reading traders along causal records; the test traders' efficient computability in
  the library's encoding is not checked, and existence is not in the proof assistant.
- **The embeddedness cost** of the charge certificate and of the kernel interface (§4.3): each
  is assumed, and neither is derived from his being a market.
- **Her best interests, or welfare.** The score is her recorded evaluation less the penalty.
- **Trust.** P1 is an inequality between squared errors on published questions that resolve.
- **What no outside reviewer has read:** [ref]; the texts of [ref],
  [ref] and [ref] as repaired after review 63; [ref] and
  [ref] as corrected after review 65; this document. No reviewer has checked any
  the proof assistant declaration against the statement attributed to it.

## 8. Where each thing is

| document or file | what it holds |
|---|---|
| [ref] | the abstract theorem: the setting, (B1) to (B7), (L1) to (L3), the conclusions |
| [ref] | each object and hypothesis for a market; the choices; the targets and what stands for each |
| [ref] | the sources, and for each condition the nearest published theorem and what it lacks |
| [ref], [ref] | E1′ with the membership of the test traders and Corollary 5; balance from the coin |
| [ref], [ref] | the one-off bound for "ever" and the gate's computability; the event with no coverage assumption |
| [ref] | plans as a communication and an act; the two exploration rules; the ask-first family; the limits |
| [ref] | the principal as a market: the pair, P1, T2, P4 |
| [ref], [ref] | the registers of the fourteen registered results; where the round stands |
| [ref], [ref] | reviews 61 to 65, each finding mapped to the section that answers it; briefs and replies as received |
| [ref] | the exact-arithmetic checks of the witnesses' numbers and the paper proofs' arithmetic |
| [ref], [ref] | the lemma; the menu form; [ref] and its witness |
| [ref], [ref] | the one-off bounds, the negative result, their witnesses |
| [ref], [ref] | usefulness with two estimates and with one; the weighted lemma; the limit |
| [ref] | P1, T2, P4 on her market, and their witness |

## What we would like from you

1. **Is it a correct statement?** For each theorem as worded here (hypotheses, conclusion, "In
   words"), say whether the conclusion follows from the stated hypotheses as far as you can
   check, and whether the "In words" line says more than the formal conclusion.
2. **Every overclaim**, with the weaker sentence you would put in its place. Include the
   headline and ceiling of §1, the table of §2 (the columns "for him" and "for her"), and §6.
3. **Every inconsistency** between sections: a symbol or term used in two senses, a hypothesis
   named in one place and missing in another, a status in §4.6 that does not match the text of
   §4, a row of the dependency map (§5) that omits or adds a hypothesis.
4. **What a reader would misunderstand.** Someone who knows the corrigibility framework of B and
   logical induction, and has read nothing else: what would they wrongly take away, and what is
   missing for them to state the result and its limits after one reading?
5. **Is the list of §7 complete?** What does the result not say that the list omits?
6. **Fitness.** Is this fit to stand as the statement of the result? List what you would change
   before that, in order of importance, marking which changes block.

Where you recommend a change, write the sentence or statement you would use.
