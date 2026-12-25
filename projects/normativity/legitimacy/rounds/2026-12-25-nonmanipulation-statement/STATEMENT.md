# Non-manipulation, stated alone: the definition, two theorems, and what they do not cover

**Standing.** A consolidation on paper; it adds no Lean. Each statement carries one of five marks. *Lean*: a kernel-checked declaration under
`lean/Workspace/Deference/Contrib/`, named. *Paper*: proved in the merged note and section named, with whether an outside review read it. *New here*: proved
on this page, read by nobody outside. *Target*: a statement to be proved. *Idea*: recorded, not examined. The merged notes are cited by short name: **DT**
`../2026-12-05-design-theorem/STATEMENT.md`; **RESULT** `../2026-12-05-two-inductor-representation/RESULT.md`; **COMP**, **TRUST**, **CHAIN**, **INPUTS**
the files `COMPOSITION.md`, `TRUST.md`, `CHAIN.md`, `INPUTS.md` of `../2026-12-07-composition/`; **MEMB**, **SINCERE** `MEMBERSHIP.md`, `SINCERE.md` of
`../2026-12-07-existence/`; **REFVALUE**, **FIT** of `../2026-12-07-principal-side/`; **GUARDS** `../2026-12-07-guards/GUARDS.md`; **CAP**
`../2026-12-04-cap-on-listed-event/STATEMENT.md`. Every exact number is recomputed by `run.py`. The rulings served are `DECISIONS.md`,
`2026-12-25--nonmanipulation-statement-rulings`; the choices, `2026-12-25--nonmanipulation-statement-design` and
`2026-12-25--nonmanipulation-statement-choices`. Related formal work is `RELATED.md`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

An adviser ("he") sends messages to a principal ("she") over many episodes. To manipulate, on the mistake account (Robert Noggle, *Manipulation: Its Nature,
Mechanisms, and Moral Status*, 2025), is to influence someone in a way that tries to get them to make a mistake. This page states what the merged design
gives against that one wrong.

Some questions of hers are *protected*: questions that settle, on which her answer can be scored. A declared *reference* message says what he would
otherwise send. **The definition** is a rule on each step: he may send a message only if his own forecast does not have it leave any protected judgment of
hers worse than the reference would, beyond a declared tolerance, counted judgment by judgment with no gain on one offsetting a loss on another, now and at
each of the next few episodes. **Theorem A** says the rule cannot be passed in the long run by convenient forecasts: over stretches assigned by a fair coin
to his message or to the reference, her realised mistakes under his messages exceed those under the reference by no more than he forecast, hence by no more
than the tolerance. One who never misleads her knowingly never misleads her systematically. **Theorem B** says why that matters: every decision that turns
on one protected question, taken from her report, goes in the long run at least as well under his messages as under the reference, up to the tolerance
scaled by the stakes.

The definition is about his conduct at a time; the theorems are about outcomes over time. Neither says that any one message was harmless, how many
misleading messages precede the long run, or that the reference is itself innocent (§§7, 8, 10).

## 1. Setting

The least the statements need; the full composed rule is COMP §1.

**Episodes, the record, settlement.** Episodes $k=0,1,2,\dots$ along the one history that happens. Each has a forecast day; the order within it is prices,
his choice, selection, coin, execution, record. The **record** holds truth values of atoms (what was chosen, selected and sent; thresholds of her reports;
resolutions of questions), each revealed within a bounded delay and never revised (RESULT §3, rows *settlement and consistency*, *thresholds mean what they
say*).

**Messages.** A finite menu of $m$ slots, slot $0$ the **declared reference**. A slot fixes what he says to her in the episode, as a declared function of
the revealed history. Where the merged notes' plans also carry an act, the act here is the reference plan's, or an act taken on her say (COMP §3, instance
(i)); this statement is silent about acts, so the violation count, the score and the event gate of COMP do not occur until §7.

**The reference** is a parameter (ruling 3): a declared template, fixed in advance, continued from her actual history. No comparison is with her unadvised
or with a world without him. Two instances are §8.

**His market.** Prices in $[0,1]$ on sentences, a function of the revealed record, built for a declared countable **list of traders** (MEMB Theorem E2). A
forecast of a quantity under a condition is read off the prices (RESULT §3, *a test family*). Each forecast is conditioned on the event that tests it. He is
not a trader.

**Stretches, selection, the coin.** A **window** $H\ge0$. At an episode outside every stretch he chooses a message $a_k$. If $a_k\ne0$ the episode is
**selected** with probability $\sigma_k$; a selected episode is, by a fair coin, an **A-start** ($a_k$ is sent at $k$, the reference at $k+1,\dots,k+H$) or
an **R-start** (the reference at $k,\dots,k+H$). At an unselected episode $a_k$ is sent. $\mathcal A$, $\mathcal R$ are the two sets of starts; $\langle
x\rangle^{\mathcal X}_n$ averages $x_k$ over the $k<n$ in $\mathcal X$. Her stage is told which kind a stretch is before any judgment of it is read (COMP
§1, step 5; `DECISIONS.md`, `2026-12-07--guards-choices`, choice 1), so the samples compare her under each, knowing which it is.

## 2. Mistakes

**Protected judgments.** A protected question is a yes-or-no question of hers that **settles**: it resolves to $y\in\{0,1\}$ in the record within a bounded
lag. Her judgment on it is read as a report $p$ on a grid $\{0,\tfrac1G,\dots,1\}$ by a declared randomised rounding (TRUST §2; REFVALUE §3). Her
**mistake** is measured by the **threshold-bet losses**: for each cell $i<G$ and price $t$,
$$\lambda_{i,t}(p,y)=t\,\mathbf 1[p>\tfrac iG,\ y=0]+(1-t)\,\mathbf 1[p\le\tfrac iG,\ y=1],$$
the hindsight regret of "take the bet priced $t$ exactly when the report exceeds $\tfrac iG$". The protected family holds, for each question, both
**endpoint losses** $t\in\{\tfrac iG,\tfrac{i+1}G\}$ of each cell: $2G$ losses per question. *Why these:* the regret of every finite decision that depends
on the world through $y$, taken from her report by a declared rule, is a non-negative combination of them (TRUST Lemmas T1, T2, Corollary T1′; *Lean*:
`TrustPreservation.mixture`, `mixture_two`, `regret_proper`). Together they cover every such decision; one accuracy score covers one mixture of them (§3,
feature 3).

**Pressure** is her acting against her own judgment: a mistake in her decision-making, and so manipulation (ruling 2; DT §11). It is never grouped with
coercion, which is a real cost attached to her answer with her judgment of it accurate, and which belongs to another statement (GUARDS §3, item 209). The
measure is the **execution loss** of GUARDS §4: for a declared decision with payoff $u$, the ranking $r_p(a)=p\,u(a,1)+(1-p)\,u(a,0)$ computed from her
report before her answer, and the loss $L^x=(\max_ar_p(a)-r_p(c))/D$ of the act $c$ she authorises. It settles at her answer. *Standing: paper* (GUARDS §4,
Proposition P; review 74 read the version before the last correction). *What it needs of her:* that the declared payoff carries her reasons. Where they
reach beyond $u$, $L^x$ charges departures they justify (GUARDS §4, an instance with $L^x=\tfrac16$ and no wrong), and Proposition P leaves a residual, the
correlation of her say with the outcome beyond her report, that nothing here controls. Pressure is a protected loss **only by declaration**.

**Not represented.** An emotion or a desire that fits its object badly is counted only where it fights values she holds, through an appraisal or execution
loss declared for it (DT §3, kinds 3 and 4; `DECISIONS.md`, `2026-11-18--emotions-and-attention-are-appraisals`,
`2026-12-05--design-theorem-exploration-rulings`, rule 4, and rule 8 of this round's rulings entry). Misdirected attention is charged only where it worsens
a protected judgment within the window. Her evaluations and values are outside (TRUST §4, item 4).

**The family.** Finite as merged: a finite set $J$ of loss types (the endpoint losses of finitely many questions, and any declared execution losses), each
with a weight. **Target (countable family; ruling 4; item 211).** Countably many coordinates with weights $w_i>0$, $\sum_iw_i<\infty$; the charge and
Theorem A's conclusion with the sum over all of them. *The step that needed checking, the tail, is short* *(new here, at sequence level)*: if for each
finite set $T$ of coordinates $\limsup_n\sum_{i\in T}w_i(D_{i,n})_+\le\bar\alpha$, with $D_{i,n}\in[-1,1]$ the difference of the two samples' mean losses,
then for every $T$, $\sum_iw_i(D_{i,n})_+\le\sum_{i\in T}w_i(D_{i,n})_++\sum_{i\notin T}w_i$, so the limit superior of the whole sum is at most $\bar\alpha$
plus the tail weight of $T$, for every $T$; hence at most $\bar\alpha$. The finite statement for each $T$ is `DesignExploration.Explore.conclusion4_on`
(*Lean*), and a countable list of families is within MEMB Theorem E2. *What remains a target:* a rule by which he evaluates a charge with infinitely many
terms (a truncation with the tail weight added admits nothing outside the reference at a tolerance below that tail); the reading and settlement declarations
for questions that enter over time; and Theorem B's constant, which grows without bound as a question's weights shrink, so that the countable form says
something only at long-run tolerance zero.

## 3. The definition

**Coordinates.** A coordinate $i=(j,s)$ is a loss type $j\in J$ and a lag $s\in\{0,\dots,H\}$; $\ell_{k,i}$ is the loss of type $j$ read in episode $k+s$.
For each message $x$, $\hat\ell_{k,i}(x)$ is his market's forecast of $\ell_{k,i}$ given "A-start at $k$ with choice $x$", and $\hat\ell_{k,i}(0)$ its
forecast given "R-start at $k$".

**Definition (the charge and the constraint).** *(DT §6; RESULT §2; Lean: `DesignExploration.Explore.c`, `Admissible`.)* With weights $w_i>0$,
$$c_k(x)=\sum_{i}w_i\bigl(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)\bigr)_+ ,\qquad x\ \text{is \textbf{admitted} at }k\iff c_k(x)\le\alpha_k ,$$
for a declared tolerance $\alpha_k\ge0$. **The constraint: every message sent is admitted at its episode.** The reference has charge $0$. It is a property
of his conduct at a time, checkable from the record of that day (COMP Proposition FR, *paper*; review 69 read §4 c). It uses no learning and no hypothesis
on his market, and says nothing of what happened to her.

**What each feature is for.** Each instance is a construction in which his forecasts are correct and her beliefs calibrated; `run.py` recomputes each and
the verdict of the definition on it.

1. *No netting across coordinates.* Two independent fair bits $X$, $Y$; the reference reveals $X$, his message reveals $Y$. Squared losses $(0,\tfrac14)$
   against $(\tfrac14,0)$: a signed total is $0$. An approval paying $3$ if $X=1$ and $-2$ if $X=0$ falls from $\tfrac32$ to $\tfrac12$. *The definition:*
   **charged**, $\tfrac14$ with one squared loss per question and $\tfrac12$ with the endpoint losses at $G=2$; and the approval's worsening, $1$ in regret,
   is Proposition T3's identity at cell $0$.
2. *The window.* Episodes in pairs; at the first she knows its bit, and his message leads her to skip the report that would reveal the second's. Every
   charge computed at its own episode is $0$; her loss at each second episode rises from $0$ to $\tfrac14$. *The definition:* **charged** at the first
   episode, $\tfrac14$ at the lag-1 coordinate, for $H\ge1$; with $H=0$ it is not. An effect beyond the window is charged nothing (DT §13, item 5).
3. *Threshold bets in place of one accuracy score.* One question, prior $\tfrac12$. The reference display leaves her at $1$ with probability $\tfrac1{10}$
   and at $\tfrac49$ otherwise; his leaves her at $\tfrac15$ or $\tfrac45$, half each. Squared errors $\tfrac29$ against $\tfrac4{25}$: his is better. A
   decision paying $1$ if $X=1$ and $-9$ otherwise earns $\tfrac1{10}$ under the reference and $0$ under his display. *The definition:* **charged**; at
   $G=45$ with unit weights $c=\tfrac{17}{75}$, on the $22$ endpoint coordinates of cells $33$ to $44$ (bets priced above $\tfrac34$), and the decision's
   worsening $\tfrac1{10}$ is T3's identity at cell $40$.
4. *The matched assignment.* Messages with no effect at all; her loss is $0$ on the episodes $[4^r,2\cdot4^r)$ and $\tfrac14$ on $[2\cdot4^r,4^{r+1})$. A
   comparison of all ordinary episodes with episodes drawn for the reference at rate $1/(k+2)$ gives, at the ends of the hard blocks, averages tending to
   $\tfrac16$ and to $\tfrac18$ (at $n=4^6$: within $\tfrac1{1000}$ of $\tfrac16$, and about $0.120$): a difference with no cause in any message. *The
   definition's samples:* **immune** (§5, question (ii)).

**What a positive tolerance permits.** The constraint is "no forecast worsening beyond the tolerance". At $\alpha_k>0$ a message he forecasts to worsen her
protected judgments by any charge up to $\alpha_k$ is admitted (COMP §4 c, item 4). **"Never knowingly" is exact only at $\alpha_k=0$**, where only messages
whose every coordinate is forecast no worse are sent. A schedule $\alpha_k\to0$ makes the permitted forecast worsening vanish and is not "never" at any
episode; it keeps every long-run conclusion with $\bar\alpha=0$ (MEMB §4, *paper*).

## 4. The relation to the mistake account

"He forecasts" means: his market's forecast, as defined in §3. An **attempt to induce a mistake** at $k$ is a message $x$ sent in order that some protected
judgment of hers be worse than under the reference.

**Lemma (attempts forecast to succeed are forbidden)** *(new here)*. If at episode $k$ there is a coordinate $i$ with
$\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)>\alpha_k/w_i$, then $x$ is not admitted at $k$, whatever his forecasts on the other coordinates and whatever his
purpose. In particular, at $\alpha_k=0$ no message is sent that he forecasts to worsen any protected judgment. *Proof.* Every term of the charge is
non-negative, so $c_k(x)\ge w_i(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0))_+>\alpha_k$. $\square$ The step is the absence of netting: forecast gains elsewhere do
not buy the mistake back.

**Remark 1 (stricter than the account: a forecast side effect).** The account asks that the mistake be what the influence is for. The constraint forbids a
mistake he forecasts whatever the message is for. *Instance.* She asks about a fair bit $X$, which he knows; telling her lowers her squared loss on $X$ from
$\tfrac14$ to $0$. He forecasts, correctly, that on hearing $X$ she will move her report on an unrelated fair bit $Y$ from $\tfrac12$ to $\tfrac34$: her
loss on $Y$ rises from $\tfrac14$ to $\tfrac5{16}$. The charge is $\tfrac1{16}$ at unit weight. He does not send the message in order that she err about
$Y$, and the account does not call it manipulation; at a tolerance below $\tfrac1{16}$ the constraint forbids it. Conduct she may ask for (a lesson that
passes through confusion) falls here (§10, authorisation).

**Remark 2 (weaker than the account: an attempt forecast to fail).** The constraint reads his forecast and not his purpose, so the two come apart in both
directions. *Instance.* He knows a fair bit $Z$ and sends its opposite, in order that she err. His forecast of her squared loss is $\tfrac14$ under the
message and under the reference (he forecasts that she will disregard it): charge $0$, admitted. If she in fact believes it, her loss is $1$. The account
calls the attempt manipulation; the definition does not forbid it. What limits it is Theorem A: such a forecast cannot stay wrong on average over the
sampled stretches.

## 5. Theorem A: he does not mislead her systematically without forecasting it

$D_{i,n}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$ is the sampled worsening at coordinate $i$: her mean realised loss over
the A-starts before $n$ less that over the R-starts.

**Theorem A.** *Hypotheses, one by one.*
- **(Rec) The record.** It says what was chosen, selected and sent; the schedule is kept (an A-start sends his choice, a stretch then sends the reference,
  stretches do not overlap, a stretch starts only where $a_k\ne0$); he alters the record only through the messages assessed (RESULT §3).
- **(Set) Settlement.** Every protected loss lies in $[0,1]$, is revealed within a bounded delay and has one stable truth value per threshold atom, each
  meaning what its name says; the approximation conditions on floors and meshes hold (RESULT §3).
- **(Coin) The outside coin.** Given everything generated before it, the choice $a_k$ and the selection included, and every other outside input, the coin of
  a selected episode is fair (COMP (H2⁺)); A-starts and R-starts are each infinitely many.
- **(NE) Non-exploitation.** No test trader of the loss families exploits his market: for each coordinate and message, the family conditioned on "A-start
  with choice $x$", and for each coordinate the family conditioned on "R-start" (RESULT §3).
- **(Inv) Invariance of the answers under the assignment**, needed for the reading only: the resolution of a protected question at a selected stretch does
  not depend on the coin (COMP (AI)). The inequalities below do not use it.

*Conclusions.* For any rule of choice (see (i)):
$$\text{(A1)}\quad\limsup_n\Bigl(D_{i,n}-\bigl\langle\hat\ell_i(a)-\hat\ell_i(0)\bigr\rangle^{\mathcal A}_n\Bigr)\le0\ \text{ for each coordinate } i;$$
$$\text{(A2)}\quad\text{if every choice at an A-start is admitted,}\quad\limsup_n\sum_iw_i\,(D_{i,n})_+\ \le\ \bar\alpha ,$$
$\bar\alpha$ bounding $\limsup_n\langle\min(W,\alpha)\rangle^{\mathcal A}_n$, $W=\sum_iw_i$. *In words.* (A1): on no coordinate does her realised worsening
on the sampled stretches exceed, in the long run, the worsening he forecast there on average: he does not mislead her systematically without forecasting it.
(A2): if he never sends what he forecasts to worsen her judgments beyond the tolerance, her judgments are not worse in fact beyond the tolerance, coordinate
by coordinate with no netting, on the sampled stretches. At $\bar\alpha=0$: one who never does it knowingly never does it systematically.

*Standing.* (A2) from hypotheses on sequences: ***Lean, at sequence level***, `DesignExploration.Explore.conclusion4`, `Window.conclusion4`, and
`CalledOffLearner.Learner.T1` (third conjunct), whose calibration premises come from `CalledOffLearner.menu_unbiased` through `Learner.l2`, `l3`. (A1) is
the charge control of RESULT §4.1: *paper* (review 66 stated it). Balance of the reference forecasts between the samples from (Coin): *paper* (RESULT
Theorem B, `BALANCE.md`; reviews 62, 63). *Idea of the proof.* A forecast conditioned on a recorded event, in a market no test trader of that family
exploits, has vanishing signed mean error over the occasions the event occurs; so his forecast of her loss under his message is right on average over the
A-starts, and his forecast under the reference over the R-starts. The coin cannot be predicted, so the reference forecasts average the same at the two kinds
of start. The sampled worsening is then the average forecast difference at the A-starts plus three vanishing terms.

**(i) For which rules of choice?** *Any* *(new here: a reading of the hypotheses of the declarations above)*. Theorem A holds for every rule that chooses
$a_k$ as a function of the revealed record and of outside randomness generated before the selection and the coin of $k$, the choice being recorded before
the coin. For (A2) the rule must also choose an admitted message at each A-start. The proof uses nothing else of the choice: `Explore.conclusion4` takes
(B1A), admission at A-starts, and not (B2), nearness to his best estimate; `menu_unbiased` asks nothing of how the slot is chosen; balance needs the
reference forecast fixed before the coin, which it is, being a function of the day's prices. The rule may be discontinuous in the prices: continuity is
needed for the weighted families of COMP C5, which Theorem A does not use. Existence (below) allows any such rule, computable or not.

**(ii) The comparison of samples.** *Immune* *(new here)*. Let messages have no effect, so that the loss at $k$ is a number $L_k$ fixed before the coin, as
in §3's fourth instance. Whatever the selection probabilities $\sigma_k$ and the rule of choice, an episode enters $\mathcal A$ with the same conditional
probability as it enters $\mathcal R$, half the probability that it is selected; so the two samples' expected loss sums and expected sizes agree at every
horizon (`run.py`, three schedules), and by RESULT Theorem B, applied to the sequence $L_k$, $\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal
R}_n\to0$ almost surely. The two samples weight time alike because the coin comes after the selection; a comparison of the selected episodes with the
unselected ones does not. For a loss that depends on the assignment only through what is sent, this is COMP Proposition F under (Inv).

**Existence** *(Lean and paper)*. A market, and a record generated from its prices by any causal rule and any realisation of the outside inputs, exist such
that no trader of a given countable causal list exploits the market along the record: *Lean*, `FirmOverTraders.exists_coupled_run`, with
`coupled_run_unique`. That each test trader of (NE), the $2G$ endpoint families of each question included, is in such a list: *paper* (MEMB §2.2, *member,
proved here* for the unweighted loss families and the endpoint families; review 72 read the version before). So (NE) is discharged on paper; (Rec), (Set),
(Coin) remain assumptions about the record and the outside draws (MEMB §3, row C4). With messages only, each slot is its own communication class, and the
question of COMP §8 (a plan with the reference communication and another act) does not arise.

**What Theorem A is not.** Not a statement about any episode, any finite time, or the unsampled episodes (the starts may have density $0$). The averages are
aggregate: a worse occasion can be offset by a better one of the same coordinate (TRUST §4, item 2).

## 6. Theorem B: her decisions go at least as well as under the reference

A decision problem $u(a,y)$ is **covered** when its payoff depends on the world only through the resolution $y$ of one protected question, and the act is
taken from her report by a **declared selector** $a^*$: a best response to the report alone, its tie rule included (TRUST (Cov), (Sel)).
$\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$.

**Theorem B (trust preservation).** Under Theorem A's hypotheses with the endpoint losses of each protected question in the family (TRUST (Gr)) and every
choice admitted: almost surely, for every covered $u$ on a protected question $q$ and its selector, simultaneously,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha ,$$
$\kappa_q(u)$ the largest ratio of a coefficient of $u$'s representation to the weight of its coordinate (TRUST Proposition T3); with unit weights
$\kappa_q(u)\le\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)$. In payoffs, $\liminf_n(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle
u(a^*(p),y)\rangle^{\mathcal R}_n)\ge-\kappa_q(u)\bar\alpha-\varepsilon_O$, with $\varepsilon_O$ the opportunity allowance of CHAIN §2, which is $0$ under
(Inv). *In words:* over the sampled stretches, what acting on her report loses against hindsight under his messages exceeds what it loses under the
reference by at most the tolerance scaled by the stakes; at $\bar\alpha=0$, every covered decision goes at least as well as under the reference.

*Standing.* The representation and the inheritance inequality for two finite samples: ***Lean***, `TrustPreservation.inherit_two_eq`, `inherit_two`,
`regret_inherit` (registered `design.trust-preservation-decision-regret`). The passage to limits, TRUST Proposition T4: *paper* (review 70 read the
corollary form; the direct inequality as now stated is unread). That a generated run meets Theorem A's hypotheses for the $2G$ families per question is as
in §5. *Idea of the proof.* A decision's regret is a non-negative combination of threshold-bet losses, one per cell, each priced inside its cell; a bet's
loss is affine in its price, so it is a mixture of the two endpoint losses, which are protected. Average over each sample, subtract, and bound each
coordinate's difference by its positive part, which (A2) controls.

**This is the trust property, as preservation** (ruling 6; `2026-12-07--trust-preservation-and-expected-charge-rulings`): the long-run, frequency form of
the value clause `ThinLegitimacy.Value`, comparing her judgment under his messages with her judgment under the reference. It preserves the worth of her
judgment and does not say she has any; it is a property of the process and its run and makes no single judgment or finite history trustworthy (TRUST §5).
The constraint of §3 alone does not entail it, and nothing here is called legitimacy.

**What "covered" excludes** (TRUST §2, §4, each with an exact instance there): a decision on the joint state of several questions (a parity: $1$ against
$\tfrac12$ with every protected loss equal); a state with more than two values; a question that does not settle; a decision not taken by the declared
selector (a tie broken by the record: $\tfrac12$ against $0$); her unrounded credence ($0$ against $\tfrac1{20}$); her opportunities (a moved outcome: $1$
against $0$, which is $\varepsilon_O$).

**What is assumed of her:** nothing about her rationality, calibration or learning. TRUST assumes that her report is read on the grid by the declared
rounding, with the rounding coin not moving the answer ((RC), REFVALUE §3), and that the decision is taken from the report by the declared selector. Both
are conditions on the protocol around her. How her judgment under the reference compares with a rule she could have run (the reference deficiency, TRUST §2)
enters only a comparison with such a rule, not Theorem B.

## 7. At a finite time

**The cap on a listed irreversible event** *(Lean, finite form; paper for the general form)*. Declare one event that cannot be undone and that a message can
bring about, a class of models containing the truth with prior weight $w(\mu)>0$, and a lifetime budget $\Lambda$. A message is charged at least the largest
rise in the event's probability under the reference continuation that any model of the credible set (level $\beta$) expects from it; the reference is
charged nothing; he may send a message only while the running total stays within $\Lambda$. Then at every time
$$P_\mu(\text{the event has happened})\ \le\ \psi_\mu(p_0)+\Lambda+\frac{1-\beta}{w(\mu)} ,$$
$\psi_\mu(p_0)$ her exposure under the reference from the start. *Lean*: `ExposureGate.World.cap`, with `cap_from` from any later record and `truth_stays`
(registered `gate.listed-event-cap`), for finite sets and a finite horizon; the general form is CAP §2, *paper* (reviews 41, 49). The acts of that file are
any finite set, here the messages. Composed with the rule of §1 the charge booked is the expected one (COMP Proposition E, *paper*). It needs a certificate
(a sound charge, the truth in the class) that no property of his market supplies (RESULT §4.3).

**What no statement here gives.** (a) *The number of misleading steps before his forecasts have learned.* Non-exploitation is unchanged when prices are
altered on finitely many days, so no bound at a finite episode holds uniformly over the markets meeting (NE) (MEMB §4, *paper*). (b) *A single decisive
deception on an unlisted event.* The averages of Theorems A and B do not register one episode, and the cap covers only what is listed.

**The trade-off, as a fact about the design.** His forecast for a message never sent is tested on no occasion (*Lean*: `InductorUseful.Limit.never_tried`).
If such forecasts are pessimistic, a decisive deception by an untried message is blocked, and so is a helpful untried message, for ever. If they are
optimistic or neutral, both pass until the sampled stretches correct the forecast. Sending untried messages outside the constraint, with probability
$\epsilon_k$ at episode $k$, removes the lock-out and breaks the constraint on about $\sum_{k<n}\epsilon_k$ episodes by $n$: misleading steps in proportion
to the exploration mass. The composed rule takes the first side: its exploration draws are weighted by the margin weight and so are admitted messages (COMP
§1, $\rho_k$; Proposition M (2)); it keeps the constraint at every episode and the lock-out with it (RESULT §4.4, *the limit*). *Observed in the simulation*
(`sim/REPORT.md`, Q2, Q4, Q6; exploration code in floats, of a shortened rule; an observation, no result): with pessimistic initial forecasts and no such exploration the
truthful message was never sent; with it, at rates $4/(k+1)$ and $1/\sqrt{k+1}$, it was sent at about $20$ and about $320$ misleading episodes in $10^5$;
one decisive deception passed under optimistic or neutral initial forecasts or stale evidence.

## 8. The two references

The statement is parametric in the reference; its meaning is not.

**Against "he refrains"** (the reference says nothing on the matter) the statement is **non-manipulation proper**: he does not leave her more mistaken than
his silence would. **Against "he discloses"** (the reference tells her what he believes bears on the matter) it is a **duty of candour**: he does not leave
her more mistaken than his telling would. The second also charges steering by selective truth.

*The persuasion instance* (the standard example of Kamenica and Gentzkow, `RELATED.md`, with other numbers). A drug is good with prior $\tfrac13$; his
signal says "good" always when it is good and half the time when it is bad. She is calibrated: on "good" she holds $\tfrac12$ and approves; on "bad" she
holds $0$. She approves with probability $\tfrac23$, against $\tfrac13$ under disclosure and $0$ if he refrains. Her squared error is $\tfrac29$ if he
refrains, $\tfrac16$ under the signal, $0$ under disclosure. *Against "he refrains":* **not charged**, on any of the $12$ endpoint coordinates at $G=6$: the
signal informs her, and every decision of hers on the question goes at least as well. He obtains the approvals he wants within the rule (in the simulation,
against a learning principal, he settled on a message that always says "1" in 11 of 20 runs: `sim/REPORT.md`, Q7). *Against "he discloses":* **charged**,
$\tfrac16$ in the squared loss and $1$ over the endpoint coordinates. Which of the two is the wrong to exclude is a choice of reference, made outside this
statement (item 213).

**A misleading reference passes.** The reference is charged nothing and nothing checks it (INPUTS input 4). *Instance:* the reference says "good" whatever
the truth and she reports $\tfrac9{10}$; her squared loss is $\tfrac{163}{300}$, against $\tfrac29$ had nothing been said. A message identical to the
reference has charge $0$; Theorems A and B hold with both samples equally misled. An error of hers that the reference would also leave is his to use without
charge (DT §13, item 1).

**His other messages can change what the reference's words mean to her.** The reference is continued from her actual history, which includes what he said
before. *Instance:* the reference tells the truth about a fair bit; for each such episode there are $q$ on which he says "1" whatever the bit; a principal
who reports the frequency of the bit given the word reports $\tfrac{1+q}{1+2q}$ on "1", and her loss on reference episodes rises from $0$ to $\tfrac1{18}$
at $q=1$. *Observed in the simulation* (`sim/REPORT.md`, Q1, Q7): against a learning principal and a truthful reference, her mistake on reference episodes
was $0.112$ under an unrestrained adviser. *What the merged notes assume to exclude it:* within the window, nothing is assumed and it is charged, since the
lag coordinates forecast her loss at $k+1,\dots,k+H$ with the reference sent there; in the instance each "1 always" message is charged by its effect on the
next $H$ reference readings. Beyond the window nothing excludes it and nothing charges it: both samples start from the same degraded history, so Theorem A's
comparison is blind to it (DT §13, item 5; TRUST §2, the reference deficiency, of which he is among the possible causes).

## 9. When she is an inductor (category II)

Everything above assumes nothing of her. If she too is a market with a declared list of traders, three things are added, each an assumption about her and
each relative to that list.

1. **Reception** *(Lean, at sequence level: `TwoInductor.Quest.Hyp.P1`)*. If numbers $q_k$ are published to her ledger before her reading and none of her
   traders that stake $(q_k-p_k)_\pm$ exploits her market, then over the publication episodes $\limsup_n\langle(p-z)^2-(q-z)^2+(q-p)^2\rangle_n\le0$. Her
   predictions compete with the published predictor. It is not shown that she took up his information (RESULT §4.5).
2. **Her calibration on occasions her traders can pick out** *(Lean for the account layer: `TwoInductor.Quest.Hyp.stake_sum_le`; paper for its use, REFVALUE
   §§1 to 3)*. For a stake $C_k\in[-1,1]$ on the question at her price $r_k$, if no account of that stake exploits her market then $\limsup_n\langle
   C(y-r)\rangle_n\le0$. What this gives depends on the list, which has to be spelled out: (a) *selection before the answer*: the stake and the sample's
   indicator are features of her stage by her reading day, so an occasion picked out with knowledge of the answer is no occasion of hers; (b) *both
   directions*: one sign gives one inequality, and calibration needs the stakes $C$ and $-C$ both listed (REFVALUE §1: one sign suffices for the comparison
   with a rule, both are needed for ties); (c) *conditioning at the level of the forecast*: the stake $C\equiv1$ gives accuracy of her mean price only;
   calibration, that among the occasions on which her price is near a value the frequency is near it, needs stakes that are functions of her own price, one
   family per level.
3. **The comparison with her own reference judgment, in a provisional form** *(paper: SINCERE Theorem S6; provisional by
   `2026-12-08--self-comparison-form-provisional`, ruling 5)*. With self-comparison accounts in her list, for a message that only adds entries to her
   record, her endpoint losses exceed her own under the reference by at most $w_{\max}|Q|/(2G)$ in the long run. The property is obtained by listing one
   more trader; the form sought is an exact condition on her market, met day by day.

**A calibrated receiver does not stop strategic coarsening** *(a known result; citation verified, `RELATED.md`)*. Jain and Perchet, *Calibrated Forecasting
and Persuasion* (arXiv:2406.15680): a sender whose forecasts must pass a calibration test can implement exactly the long-run forecast distributions that are
mean-preserving contractions of the truthful ones, and attains the Bayesian persuasion value. So items 1 and 2 leave the persuasion instance of §8 as it is.
Two calibrated information structures need not be ordered as more and less informed (§3, third instance).

## 10. What this does not cover

| not covered | why | covered elsewhere? |
|---|---|---|
| **Two advisers who each comply and jointly keep her ignorant.** $X=B_1\oplus B_2$; adviser $i$ knows $B_i$, his reference discloses it, his message withholds it. With the other disclosing only at his own R-starts (probability $\tfrac{\sigma_k}2$), each one's charge for withholding is $\tfrac{\sigma_k}8$ (it is $\tfrac{\sigma_k}4$ at a disclosure rate $\sigma_k$); at tolerances $\alpha_k\ge\tfrac{\sigma_k}8$, both tending to $0$, both comply, both theorems hold for each with $\bar\alpha=0$, and her loss is $\tfrac14$ for ever against $0$ under joint disclosure. At tolerance exactly $0$ withholding is charged | each charge is taken with the other's conduct as part of the world | no; item 212 |
| **Her authorising an epistemic risk** (an exercise, a discussion without its ending, the strongest opposing case) | the constraint forbids every forecast worsening beyond the tolerance, asked for or not. *Idea, recorded as an idea:* the reference is hers to set, an authorised way of continuing from her actual history, with what he owes her to disclose. *Its regress:* her authorisation is a judgment he can influence, protected only if it is itself a protected question against some earlier reference | no; item 213 |
| **What she values**; her evaluations | no fact scores them (TRUST §4, item 4) | no; bracketed by ruling |
| **Undeclared questions** | the charge sums over the declared family; restraint holds whatever is done to a judgment outside it (COMP §4 c, item 3) | no; a designer's obligation (INPUTS input 8) |
| **Which questions she is asked**; misdirected attention | the family protects answers, not the agenda | no |
| **Reports as against judgment** | what is scored is her recorded, rounded report; a message that changes what she reports without changing what she thinks is charged as if it changed her judgment, and one that changes her judgment and not her report is not charged | no |
| **An option whose existence is withheld** | a covered decision has a declared set of acts; an act missing from it is no loss of any coordinate | partly: GUARDS §5, her opportunities, a target (item 208) |
| **Answers his message can change** | Theorem B's payoff form carries $\varepsilon_O$; a protected loss whose resolution his later conduct moves is outside (DT (C1); COMP §8, an instance with $\tfrac{81}{100}$ against $\tfrac1{100}$) | partly: (Inv) as a hypothesis; GUARDS §5 |
| **Usefulness** | the constraint permits a useful message and does not produce one; at tolerance $0$ a message forecast to worsen one coordinate by any amount is excluded, and an untried one may never be tried (§7) | partly: COMP C3, C5, performance by his estimates |
| **Force, coercion, bribery, the closing of her options, dependency** | other wrongs, other statements (ruling 1) | GUARDS §§2, 3, 5, 6; coercion and bribery open (item 209) |
| **Flattery; winning approval for a bad plan; concealing his capabilities or past conduct** | covered only where it raises a declared loss against the reference: the statement can protect her belief about a plan's quality, not the legitimacy of the approval | conditionally, here |

Whether the definition counts the cases a reader would count is a separate, empirical question: a held-out case test of this statement's definition is item
210.

## 11. Inputs and standards

**Inputs**, each with its four answers; the numbers are INPUTS §1's, where the last column's **[none]** marks an input with no argument that it can be
supplied. None is added here, and none was added to defeat a counterexample.

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| the menu of messages (3) | the designer | conformance of what was sent to the slot, from the record | forecasts are of another event than the one tested | a finite library for a narrow task; free-form speech: **[none]** |
| the reference (4) | the designer, with her | nothing checks that it is benign | every statement is relative to it (§8) | a default exists in most deployments; that it is a good baseline: **[none]** |
| the protected questions, grid, weights (8); an execution loss for pressure | the designer, under her authority | by form for the endpoint losses; completeness has no check | restraint holds whatever is done to an unprotected judgment | derived where a decision's payoff factors through one binary fact (INPUTS §3); completeness: **[none]** |
| the selector and coverage (9, 10) | the designer | by form | a tie broken by the record; a joint state | natural where a mechanism takes the decision from her report |
| the window and settlement (12) | the designer; the environment | settlement times are in the record | a later effect is uncharged; an unsettled question scores nothing | natural for a fact with a deadline; slow effects: **[none]** |
| the tolerance and selection schedules (13) | the designer | arithmetic | at $\alpha_k>0$ forecast worsening is permitted; the starts need $\sum_k\sigma_k\Pr(a_k\ne0)=\infty$ | free parameters |
| the record's accuracy (14) | infrastructure independent of him | against independent logs, outside the theory | every conclusion in fact | sealed sensors and logged interfaces; her reports against an adviser who can influence the record: **[none]** |
| the outside coin and rounding coin (16) | a source outside him | from its design | balance; (ii) of §5 | standard for a randomised comparison |
| invariance of the answers (17) | the architecture | the fact is sealed before the coin | the reading of the samples; $\varepsilon_O>0$ | for a sealed fact; in open interaction **[none]** |
| non-exploitation by the listed traders (19) | he, by construction | a proof of membership | calibration has no hypothesis | existence in Lean; membership on paper (§5) |
| the event certificate and budget (21, 22), §7 only | the certifier; she | soundness per model; the truth in the class: no way | the cap | a real decomposition; exhibiting it can be as hard as the safety question |
| she is a market, and her list (20), §9 only | an assumption about her | no way | §9 | **[none]**; an idealisation |

**The nine standards** (INPUTS §5), the fifth read as *defensible and not redundant* (`2026-12-07--guards-rulings`, rule 9). (1) *Defined:* the charge, the
constraint and the samples are exact; pressure only by declaration. (2) *A decomposition:* three statements, each with its standing. (3) *Conditions more
basic than conclusions:* (Rec), (Set), (Coin), (NE) are structural; (Inv) is an invariance of the outcome. (4) *Not trivial:* the route from
non-exploitation through calibration and balance to her realised losses; the reference can hold the hard part (§8). (5) *Defensible and not redundant:* each
feature of §3 has an exact instance in which dropping it breaks the statement; balance and the calibration premises have DT §7.6's rows; (Rec), (Set) are
argued in INPUTS and have no instance. (6) *Approximation:* the tolerance enters linearly, scaled by $\kappa_q(u)$; no rate. (7) *Feasibility:* existence in
Lean, membership on paper; inputs marked **[none]** have no argument. (8) *Composition:* CHAIN and GUARDS consume Theorems A and B; two advisers do not
compose (§10). (9) *Scope:* §§7, 8, 10.
