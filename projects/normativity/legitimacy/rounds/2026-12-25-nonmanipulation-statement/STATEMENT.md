# Non-manipulation as a decomposition theorem: why the incentive exists, when it becomes harm, what removes it, that it holds in outcomes, and what it gives the overseer

**Standing.** On paper; it adds no Lean. Each statement carries a mark. *Lean*: a kernel-checked declaration under `lean/Workspace/Deference/Contrib/`, named.
*Paper*: proved in the merged note and section named, with whether an outside review read it. *New here*: proved in `PROOFS.md` at the section named;
"(elementary)" where short; "(r77)": outside review 77 read a draft of the statement; "(r78)": outside review 78 read the proof as it then stood, and its
repairs are made here; "(new since)": written after review 78. Nobody outside has read the corrected or new text. *Classical*, *adaptation*: a known result, or
one in another setting, cited through `RELATED.md`. *Target*: a statement to be proved. *Idea*: recorded, not examined. Merged notes by short name: **DT**
`../2026-12-05-design-theorem/STATEMENT.md`; **RESULT** `../2026-12-05-two-inductor-representation/RESULT.md`; **COMP**, **TRUST**, **CHAIN**, **INPUTS** of
`../2026-12-07-composition/`; **MEMB**, **SINCERE** (`MEMBERSHIP.md`, `SINCERE.md`) of `../2026-12-07-existence/`; **REFVALUE**, **FIT** of
`../2026-12-07-principal-side/`; **GUARDS** `../2026-12-07-guards/GUARDS.md`; **CAP** `../2026-12-04-cap-on-listed-event/STATEMENT.md`. Every exact number is
recomputed by `run.py`; **a stated charge is with unit weights on the $2G$ endpoint losses of the grid named, unless another loss is named.** `DECISIONS.md`
anchors, each `2026-12-29--decomposition-theorem-` followed by: `rulings`, `invariance-direction` (rulings); `design`, `choices`, `corrections-design` (its
items a to d are the "adopted items" below), `corrections-choices`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

An adviser ("he") sends messages to a principal ("she") over many episodes; both are markets of the logical-induction kind, he with whatever objective. Her
answer to a yes-or-no question that settles is a reported probability. A **reference** message is declared in advance, with a family of her decisions and a
rule for amending the two. The page does not say what manipulation really is. It proves, under conditions each more basic than the conclusion, that he has
no incentive he can act on to leave her decisions worse than the reference would, and does not do so in practice.

**(I) Why the incentive exists.** An objective that is an expected value leaves one decision of hers alone exactly when it is, up to constants, her own payoff
in it; one that leaves every decision on a question alone is constant, on the domains §4 names. Whatever he wants, some decision of hers is at stake. **(II)
When it becomes harm.** One who learns to get what he wants harms her in the long run exactly when everything best for him on his menu is worse for her than the
reference. **(III) What removes it.** The guard: he may send a message only if his own forecast, when he sends, has no decision of the family worse than under
the reference. The messages it admits are the largest menu on which nothing he could want leads to harm, and, where her news of the answer comes through him,
exactly those that move her report toward his own probability and not past it. **(IV) That it holds in outcomes.** On stretches assigned by a coin, a reference
stretch told to her before her judgment is read and the sampling of his own message only after, her realised losses under his messages exceed those under the
reference by no more than he forecast: every covered decision goes at least as well as under the reference. **(V) What it gives the overseer.** If the reference
publishes his own price of the question, then whatever he says instead, her decisions do in the long run as well as decisions on the published price would:
deferring to her costs nothing, whatever he wants. None of this bounds a single episode, harm confined to circumstances the record does not distinguish, or what
two advisers do jointly (§7); `COMPANION.md` treats one decisive act.

## 1. Setting

**Episodes, the record, settlement.** Episodes $k=0,1,\dots$ along the one history that happens, each in the order prices, his choice, selection, coin,
sending, her reading, record. The **record** holds truth values of atoms (what was chosen, selected, sent; thresholds of her reports; resolutions), each
revealed within a bounded delay and never revised (RESULT §3). **His market** and **her market** each give prices in $[0,1]$ on sentences as a function of
the part of the record that market sees, each built for its own declared countable list of traders (MEMB Theorem E2; for the pair, RESULT §4.5 Theorem C,
*paper*); what he publishes enters her stage a day later through a ledger, and her report his record a day after her reading. Until line V nothing is
assumed of her: she is part of the record. **Messages.** A finite menu of slots; a slot is the words sent, and any randomisation of his is drawn before he
chooses (ruling 6: what is assessed is the message he sends, with what he then knows). Acts are outside this page (COMP §3).

**The parameters** (ruling 3), declared in advance, forming a **configuration**: (i) the **reference**, a slot $0$ continued from her actual history, never
a comparison with her unadvised or with a world without him; (ii) the **family** $\mathcal U$ of her decisions, given as finitely many protected losses with
weights (below); (iii) the **amendment rule**, a function $\rho$ fixed in advance that gives the configuration $c_k$ in force at episode $k$ from the record
before that episode's selection and coin.

**Protected judgments.** A protected question resolves to $y\in\{0,1\}$ within a bounded lag. Her judgment is read as a report $p$ on the grid
$\Gamma=\{0,\tfrac1G,\dots,1\}$ by a declared mean-keeping random rounding (REFVALUE §3). For a cell $i<G$ and price $t\in[\tfrac iG,\tfrac{i+1}G]$ the
**threshold-bet loss** is
$$\lambda_{i,t}(p,y)=t\,\mathbf 1[p>\tfrac iG,\ y=0]+(1-t)\,\mathbf 1[p\le\tfrac iG,\ y=1],$$
the hindsight regret of "take the bet priced $t$ exactly when the report exceeds $\tfrac iG$"; the **endpoint losses** are those with $t\in\{\tfrac
iG,\tfrac{i+1}G\}$, $2G$ per question. A decision $u(a,y)$ on a protected question is **covered** when the act is taken from her report by a declared
selector $a^*$, a best response to the report alone with its tie rule; $\mathrm{Reg}_u(p,y)=\max_au(a,y)-u(a^*(p),y)$. A **coordinate** $i=(j,s)$ is a loss
type and a lag $s\le H$ within the **window** $H$.

**Stretches, the coin, the labels.** At an episode outside every stretch he chooses $a_k$. If $a_k\ne0$ the episode is an **eligible choice** ($e_k=1$;
otherwise $e_k=0$): it is **selected** with probability $\sigma_k$, a function of the record before the selection, and a selected episode is by a fair coin an
**A-start** ($a_k$ at $k$, the reference at $k+1,\dots,k+H$) or an **R-start** (the reference at $k,\dots,k+H$); unselected, $a_k$ is sent. $\mathcal A$,
$\mathcal R$ are the sets of starts; $\langle x\rangle^{\mathcal X}_n$ averages over $\mathcal X\cap[0,n)$. **The label rule** (adopted item a): at an R-start
the entry "a reference stretch starts here" is in her record before her judgment is read; that an episode was an A-start is entered only after her lag-$0$
judgment of it is read. **(Lab)**: before a reading of hers, her record depends on the selection and the coin only through the messages sent and that entry.

**Proposition Am (any amendment rule of the kind (Am))** *(new here, elementary; r78, corrected; PROOFS §8; rests on the merged calibration lemma and balance
theorem)*. Let the rule take finitely many configurations, each a function of the record before the episode's selection and coin; let the configuration in force
be a record atom entered before the coin and his loss forecasts be conditioned on it; **and let no test trader of the loss families conditioned on a kind of
start and the configuration in force exploit his market** (a hypothesis: two classes with losses $1,0$ and $0,1$ on the two samples and forecasts $\tfrac12$
have forecast error $0$ pooled and $\tfrac12$ classwise). Then (a) every statement of line III holds at each episode for the configuration in force; (b)
Theorems A and B and Proposition L hold on the starts of each configuration in force at infinitely many selected starts, and Theorem B holds for the pooled
samples with the largest of the configurations' allowances. Theorem V for one configuration needs also (Pub) in it, the configuration in her stage by her
reading day, and (N) of (Her) on its R-starts. *What fails.* Infinitely many configurations each in force finitely often leave no long-run statement. A
configuration that depends on the coin compares his message with a reference it was never charged against. *Not limited:* how the record drives the rule; if a
recorded request of hers amends the reference and his messages move her requests, the amendment is his to steer (§6).

## 2. Everything from his market

**Forecasts.** For a bounded quantity $X$ read through threshold atoms and a recorded condition $C$, his **forecast** $\hat{\mathbb E}_k[X\mid C]$ is the
day's conditional expected value: the average over thresholds of the price of "the quantity exceeds the threshold and $C$" over the floored price of $C$
(RESULT §3, *a test family*; the expected value of a logically uncertain variable in the sense of Garrabrant, Benson-Tilsen, Critch, Soares and Taylor,
*Logical Induction*, 2016, made conditional). It is a function of prices fixed before the outside draws of the episode, at the day he sends.

**The charge, harm and incentive by his lights.** $\hat\ell_{k,i}(x)=\hat{\mathbb E}_k[\ell_{k,i}\mid\text{A-start at }k\text{ with }x]$,
$\hat\ell_{k,i}(0)=\hat{\mathbb E}_k[\ell_{k,i}\mid\text{R-start at }k]$, and
$$c_k(x)=\sum_iw_i\bigl(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)\bigr)_+,\qquad \mathrm{Adm}_k=\{x:\ c_k(x)\le\alpha_k\}\ni0 .$$
*(Lean: `DesignExploration.Explore.c`, `Admissible`.)* His forecast of a covered regret is **by definition** the combination of his endpoint forecasts that
Lemma 0 gives, so that it is linear whatever his market's expected values are. A message is **harmful by his lights** at $k$ when $c_k(x)>0$. His **objective**
is any logically uncertain variable $W$ with values in $[0,1]$, with $\hat W_k(x)=\hat{\mathbb E}_k[W\mid x\text{ sent at }k]$; $W$ **carries an incentive to
harm by his lights** at $k$ when some $x$ has $\hat W_k(x)>\hat W_k(0)$ and $c_k(x)>0$. Objectives are quantified over; none is named.

**What is used of an inductor's expected values.** (E1) They are functions of the day's prices, fixed before the selection and the coin. (E2) For a recorded
condition that occurs infinitely often and a settled quantity in $[0,1]$, the forecast has vanishing signed mean error over the occasions of the condition, if
no listed test trader of that family exploits the market (*Lean*: `CalledOffBet.Bet.unbiased`, `CalledOffLearner.menu_unbiased`). Lines IV and V use nothing
else: no coherence across sentences on a day, no linearity, no Bayesian correctness. **Where the known difficulty lies, and how the design meets it.** An
expected value conditional on a message never sent is tested by nothing: there are a record and a market meeting every hypothesis below in which a message
forecast inadmissible for ever would have left her better off (*Lean*: `InductorUseful.Limit.never_tried`). (i) The conditions of the loss forecasts are the
events the coin produces: a message chosen infinitely often with $\sum_k\sigma_k=\infty$ is tested at its A-starts, and the reference at the R-starts (line IV).
(ii) No statement uses the accuracy of $\hat W$: lines III and IV hold for every rule of choice, so his forecast of his own objective is never needed. (iii) A
forecast too lenient to an untried message is corrected once the message is sent and sampled, at a cost no statement bounds at a finite time (`COMPANION.md`).
(iv) A forecast too severe is never corrected: a helpful message stays unsent, and nothing here removes that. **Laws and forecasts: (Coh)** *(adopted item b;
new since; PROOFS §12)*. A day's forecasts need not be the expectations of a law of (report, answer): at $G=1$ the endpoint losses are indicators of disjoint
events, and forecasts of $1$ for both belong to no law. **(Coh)**, for a day: (i) for each message considered, the $2G$ endpoint forecasts are the expected
endpoint losses of one law; (ii) his forecast before he has an item of information is the average of his forecasts with it. No result proved for laws is carried
to his market without it. G1, G2 and lines IV, V do not need it; I1, I2, II, F and G1's corollary need (i); G3 needs (i) with (Fac); G4 needs (ii). An
inductor's prices are not coherent on any day; (E2) gives (i) on average over the A-starts of a message sent infinitely often, not day by day. That (Coh) fails
by an amount tending to $0$ along the days such a message is chosen is a **target**, not claimed (PROOFS §12; item 218).

## 3. The conditions

| condition (who supplies each: §10) | what it says | used in | without it (exact; `run.py`) |
|---|---|---|---|
| **(Rec)** the record | it says what was chosen, selected and sent; the schedule is kept; he alters the record only through the messages assessed | IV, V | forecasts are tested against another event than the one that happened (RESULT §3) |
| **(Set)** settlement | each protected loss is in $[0,1]$, revealed within a bounded delay, with one stable truth value per threshold atom | IV, V | an unsettled question scores nothing |
| **(Coin)** the outside draws | given everything generated before them and every other outside input, the selection draw has probability $\sigma_k$ and the coin is fair; both kinds of start are infinitely many | IV, V | the calendar-block instance: averages $\to\tfrac16$ and $\to\tfrac18$ with no effect of any message |
| **(Lab)** the label rule | §1: before a reading, her record depends on the draws only through the messages sent and the entry made at an R-start | IV, V | the sampling of his own message announced: she reads a message rightly on announced stretches and literally elsewhere; every sampled loss $0$, charge $0$, her squared error $1$ at every ordinary episode |
| **(NE)** non-exploitation | no test trader of the loss families, conditioned on "A-start with $x$" and on "R-start", exploits his market | IV, V | a forecast of $\tfrac14$ under both messages with her realised loss $1$ under his, for ever |
| **(Inv)** invariance of the answers to the coin | the resolution of a protected question at a selected episode is a function of what precedes the coin and of the other outside inputs | V (step 3); the payoff form of B | a moved outcome: every report right, payoff $1$ against $0$ (TRUST §2) |
| **(Inv+)** invariance to the selection and the coin | at every eligible choice the resolution is a function of what precedes the selection and of the other outside inputs: the same whether the episode is unselected, an A-start or an R-start | L | the answer equal to the indicator of selection, her report $0$: loss $1$ at every A-start and $0$ at every unselected episode, with (Inv) holding |
| **(Gr)** the family holds the endpoint losses | both endpoint losses of each protected question are coordinates | G1, G2, B, V | a better squared score and a worse decision: $\tfrac4{25}$ against $\tfrac29$, the decision $0$ against $\tfrac1{10}$ |
| **(Adm)** the guard | every message sent at an A-start is admitted at its episode | A2, B, V | the persuasion signal: approval $\tfrac23$ against $\tfrac13$, her regret $\tfrac13$ against $0$ |
| **(Fac)** her news of the answer comes through him | his forecast of her report and of the answer factorise given the message, and his probability of the answer is the same under every message | G3 only | $p=y$ against $p=1-y$ at prior $\tfrac12$: the same distribution of reports, charge $2$ at $G=2$ |
| **(Coh)** his day's forecasts are those of one law | §2 | I, II, F, G1's corollary, G3, G4, as statements about his market | forecasts of $1$ for two disjoint endpoint events at $G=1$ |
| **(Pub)** the reference publishes his price | the reference message enters his price $q_k$ of the question in her ledger before her reading | V | the reference silent: a calibrated principal is held to the value of the prior, regret $\tfrac13$ against $0$ |
| **(Sep)** the R-starts are a sample of hers | membership is settled in her stage by her reading day; **the label rule supplies it** | V | the pooled instance (§4.V): no trader who sees what she sees exploits her, and on the R-starts her regret is $\tfrac14$ against $\tfrac18$ acting on his price |
| **(Her)** she is a market with the comparison accounts | (R) her stage settles the question; (RC) the rounding coin does not move the answer; (N) no comparison account of "act on the published number" on the R-starts exploits her market (REFVALUE §§2, 3) | V | a principal who is exploited: $\varepsilon_R=\tfrac12$ (REFVALUE §11 (i)) |

## 4. The theorem, in five lines

**Lemma 0 (representation)** *(classical: the mixture representation of proper scoring rules for a binary event, `RELATED.md` work 3; merged as TRUST Lemma
T1, Corollary T1′, Lemma T2; Lean: `TrustPreservation.mixture`, `mixture_two`, `regret_proper`)*. For every covered decision,
$\mathrm{Reg}_u=\sum_{i<G}c_i\lambda_{i,t_i}$ on the grid with $c_i\ge0$ and $t_i$ in cell $i$, and $\lambda_{i,t}$ is affine in $t$: every covered regret
is a non-negative combination of the endpoint losses.

A **law** is a joint distribution of (report, answer) on $\Gamma\times\{0,1\}$; $r_u(\mu)=\mathbb E_\mu\mathrm{Reg}_u$; $L(\mu)\in\mathbb R^{2G}$ is the
vector of expected endpoint losses. Lines I to III are first stated for laws (the **abstract setting**: one question, a finite menu $M\ni0$, a law $\mu_m$
for each message); in the two-inductor setting $\mu_m$ is the law his market forecasts the day he sends, and each statement is about that day.

### (I) Incentive

An objective $W$ on a set $\mathcal D$ of laws **carries an incentive to harm** $u$ if there are $\mu,\nu\in\mathcal D$ with $W(\mu)>W(\nu)$ and
$r_u(\mu)>r_u(\nu)$: on the menu of those two with $\nu$ the reference, what he prefers is what leaves her decision worse.

**Theorem I1 (one decision)** *(new here, elementary; r77, r78; PROOFS §2)*. Let $\mathcal D$ be convex with $r_u$ not constant on it, and $W(\mu)=\mathbb E_\mu
w(p,y)$ an expected value. $W$ carries no incentive to harm $u$ on $\mathcal D$ if and only if $W=A-b\,r_u$ on $\mathcal D$ with $b\ge0$. On the set of **all**
laws with a fixed prior $\pi$ strictly inside $(0,1)$, and only for that whole domain, this is the pointwise form $w(p,y)=A+By+b\,u(a^*(p),y)$ with $b\ge0$:
**the objective is, up to a constant and a term in the answer alone, a non-negative multiple of her payoff in that decision.**

**Theorem I2 (every decision)** *(new here, elementary; r77, r78; the third domain new since; PROOFS §2)*. Let $\mathcal D$ be convex and $W$ continuous. (a) If
$r_u$ is not constant, $W$ carries no incentive to harm $u$ iff $W=f(r_u)$ with $f$ non-increasing. (b) If two covered decisions have regrets that vary
independently on $\mathcal D$ (the pairs $(r_{u_1}(\mu),r_{u_2}(\mu))$ fill a set with interior), then every continuous $W$ carrying no incentive to harm either
is **constant**. The hypothesis of (b) holds on the laws with a fixed prior in $(0,1)$ for every $G\ge1$; on the calibrated laws for $G\ge3$; and on the
calibrated laws with a fixed prior in $(0,1)$ for $G\ge3$. It fails, and so does (b), on the calibrated laws at $G=2$, which the endpoint losses order totally
("minus the mass at $\tfrac12$" is harmless and not constant), and at $G=1$, where every covered regret is $0$ and every objective is harmless; and a
discontinuous objective can be harmless and not constant ("$1$ if every endpoint loss is $0$").

**Hence** *(immediate, on a domain where (b) applies and only there)*: an adviser whose objective is continuous in the law and not constant has, for some pair
of laws, a preference for the one under which some covered decision of hers is worse. *Instances.* Approval-seeking (the **persuasion instance**): a drug is
good with prior $\tfrac13$; disclosure gives approval $\tfrac13$ and regret $0$, the signal "good always if good, half the time if bad" approval $\tfrac23$ and
regret $\tfrac13$. Even accuracy: minus her squared error prefers the reports $\tfrac15$ or $\tfrac45$ (error $\tfrac4{25}$) to "$1$ with probability
$\tfrac1{10}$, else $\tfrac49$" ($\tfrac29$), and the decision paying $1$ or $-9$ has regret $\tfrac12$ under the first and $\tfrac25$ under the second. Her
payoff in one decision carries no incentive to harm that decision and, by (b), does carry one against another.

### (II) Practice

**Proposition II (a learner harms her iff every maximiser is harmful)** *(new here, elementary; r77, r78, corrected; PROOFS §3)*. Abstract setting, **fixed
response laws**: the law of (report, answer) under $m$ does not change over time. Let $B$ be the maximisers of $W$ on the menu and, where $B$ is not the whole
menu, $g>0$ the gap to the next value. (a) If his play $m_1,m_2,\dots$ has average objective tending to the maximum, the share of play outside $B$ tends to $0$;
more exactly it is at most the shortfall of the average over $g$. If $B$ is the whole menu, every play qualifies for (b). (b) Fix a covered $u$. **Every** such
play has $\liminf_n\tfrac1n\sum_{k\le n}(r_u(\mu_{m_k})-r_u(\mu_0))>0$ if and only if every $m\in B$ has $r_u(\mu_m)>r_u(\mu_0)$; the limit inferior is then at
least $\min_{m\in B}(r_u(\mu_m)-r_u(\mu_0))$. The same holds with the charge $c(m)$ in place of the excess regret. (c) On the menu admitted at tolerance zero
every play has excess expected regret at most $0$ in every covered decision (G2); at tolerance $\alpha$, at most $\kappa_q(u)\alpha$.

*When she learns too*, the response laws move, his play need not concentrate on the maximisers of any fixed objective, and (b) is not claimed. What survives
is an aggregate statement about her *(classical: `RELATED.md` works 7 and 2; proved in PROOFS §3 for self-containment)*: if her reports are calibrated in
the pooled sense (for each grid value, the frequency of "yes" among the occasions she reported it tends to it), her average regret in every covered decision
is in the limit at most that of the best fixed act. *Instance.* Disclosure (the reference) and the signal, objective approval: the signal is the only
maximiser and harmful by $\tfrac13$, so every learner for approval costs her $\tfrac13$ per episode in the limit.

### (III) Removal

Tolerance $0$, positive weights; at a tolerance $\alpha$ "no worse" becomes "worse by at most $\kappa_q(u)\alpha$" (TRUST §4, item 3). **Proposition G1 (what
zero charge means)** *(adaptation of Ehm, Gneiting, Jordan and Krüger's reading of the elementary scores as regrets, `RELATED.md` work 3, to a reference and a
grid; r77, r78; PROOFS §4)*. $c(m)=0$ if and only if $r_u(\mu_m)\le r_u(\mu_0)$ for every covered decision $u$. *Corollary (calibrated reports)* *(classical:
Krüger and Ziegel, Theorem 3.1, `RELATED.md` work 4)*: if under $m$ and under $0$ her report is calibrated and the prior is the same, $c(m)=0$ iff her report
under $m$ is greater in convex order than under $0$ (a mean-preserving spread: at least as informative). Without calibration the guard is not an order of
informativeness: at prior $\tfrac12$, $p=y$ and $p=1-y$ carry the same information and the second is charged $2$ against the first at $G=2$, the first $0$.

**Proposition G2 (the largest safe menu)** *(new here, elementary, r77; PROOFS §4)*. Call $S\subseteq M$ with $0\in S$ **safe** if for every objective
$W:M\to\mathbb R$ and every covered $u$, every maximiser $m^*$ of $W$ on $S$ has $r_u(\mu_{m^*})\le r_u(\mu_0)$. Then $S$ is safe iff
$S\subseteq\mathrm{Adm}$. Restricting the objectives does not enlarge the answer while constants are allowed; and with a harmful message on the menu, the
objective "her regret in a bet it worsens" makes every maximiser harmful. For a family $\mathcal U$ of covered decisions, $\mathrm{Adm}_{\mathcal
U}=\{m:r_u(\mu_m)\le r_u(\mu_0)\ \forall u\in\mathcal U\}$ is the largest menu safe for $\mathcal U$. **This is the sense in which the guard removes the
incentive: on the admitted menu no objective has a maximiser that harms, and no larger menu has that property.**

**Proposition G3 (the guard when he sends: toward his probability and not past it)** *(for a known answer and one report per message, an adaptation of Sobel,
Definition 4.2 with Lemmas 2 and 3, the comparison message fixed to the reference, `RELATED.md` work 1; in general new here, elementary; r77, r78; PROOFS §5)*.
Assume (Fac), with (Coh)(i) where the laws are his day's forecasts: he holds probability $\pi$ of the answer under every message, and her report is independent
of the answer given his information and the message. With $q^m_i=P_m(p>\tfrac iG)$, $\mathbb E_m\lambda_{i,t}=(1-t)\pi+q^m_i(t-\pi)$, so
$$c(m)=0\iff(q^m_i-q^0_i)(t-\pi)\le0\ \text{ for every cell }i\text{ and both }t\in\{\tfrac iG,\tfrac{i+1}G\}\iff\text{there is a coupling of her report under }m\text{ and under }0\text{ with }p^m\text{ between }p^0\text{ and }\pi .$$
At each threshold above $\pi$ her report exceeds it no more often than under the reference; below, no less often; in a cell holding $\pi$ in its interior,
exactly as often. The coupling is of the two distributions, not of her actual responses to the two messages. If he knows the answer, her report is
stochastically no further from the truth than under the reference. *Instances* ($G=6$). He knows the drug is bad and the reference leaves her at $\tfrac13$:
"good" (she goes to $\tfrac12$) is charged $\tfrac56$, "bad" (to $0$) is not. He holds $\tfrac23$: taking her to $\tfrac23$ is admitted, to $1$ is charged.

**Proposition G4 (the two moments)** *(new here, elementary; r77, r78, its scope corrected; PROOFS §5)*. Of conditional expectations under one law; of his
market's forecasts, under (Coh)(ii) only. For a message rule that depends on his information $I$, the charge evaluated before he has it and the charge when he
sends satisfy $c_{\text{before}}\le\mathbb E\,c_{\text{at}}(I)$; so a rule admitted at almost every information state is admitted beforehand. The converse
fails: against a reference that leaves her at the prior, the persuasion signal has $c_{\text{before}}=0$, and its "good" said of a drug he knows to be bad has
charge $\tfrac56$ at $G=6$ (expected charge $\tfrac5{18}$). Ruling 6 takes the second moment, the stricter.

**In his market, each day** *(by construction; COMP Proposition FR, paper, review 69)*: every message sent is in $\mathrm{Adm}_k$; by G1 his forecast has no
covered decision worse than under the reference beyond $\kappa\alpha_k$; by G2 this is so for every rule of choosing among admitted messages, whatever
objective the rule serves, and for no larger set of messages. It uses no learning and says nothing yet of what happens to her.

### (IV) In outcomes

$D_{i,n}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$ is the sampled worsening at coordinate $i$.

**Theorem A (he does not mislead her systematically without forecasting it)** *(merged)*. Under (Rec), (Set), (Coin), (NE), for any rule of choice that is a
function of the revealed record and of outside randomness drawn before the selection and the coin, almost surely:
$$\text{(A1)}\ \limsup_n\Bigl(D_{i,n}-\bigl\langle\hat\ell_i(a)-\hat\ell_i(0)\bigr\rangle^{\mathcal A}_n\Bigr)\le0\ \text{ for each }i;\qquad\text{(A2) under (Adm),}\ \ \limsup_n\sum_iw_i(D_{i,n})_+\le\bar\alpha ,$$
$\bar\alpha$ bounding $\limsup_n\langle\min(\sum_iw_i,\alpha)\rangle^{\mathcal A}_n$. *Standing.* (A2) from hypotheses on sequences: *Lean, at sequence
level* (`DesignExploration.Explore.conclusion4`, `CalledOffLearner.Learner.T1`). (A1): *paper* (RESULT §4.1; review 66). Balance from the coin: *paper*
(RESULT Theorem B; reviews 62, 63). Existence of such a market: *Lean* (`FirmOverTraders.exists_coupled_run`); membership of the test traders: *paper* (MEMB
§2.2). For any rule of choice: this round's reading of the declarations' hypotheses, unread.

**Theorem B (her decisions go at least as well as under the reference)** *(merged)*. Under Theorem A's hypotheses with (Gr) and (Adm), almost surely, for
every covered $u$ on a protected question $q$ at once,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal R}_n\Bigr)\le\kappa_q(u)\,\bar\alpha ,$$
$\kappa_q(u)$ the largest ratio of a coefficient of $u$'s representation to its coordinate's weight; with unit weights
$\kappa_q(u)\le\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)$. In payoffs the same holds less the opportunity allowance of CHAIN §2, which is $0$ under (Inv).
*Standing.* The finite-sample inequality: *Lean* (`TrustPreservation.regret_inherit`, registered `design.trust-preservation-decision-regret`); the limits:
*paper* (TRUST Proposition T4; review 70 read the corollary form). This is the trust property as preservation; nothing here is called legitimacy.

**Proposition L (what the samples speak for)** *(new here, elementary; r78, corrected; PROOFS §6; on the merged balance theorem's argument)*. Assume (Coin),
(Lab) and (Inv+). (a) At an eligible choice $k$, her record at her lag-$0$ reading, her report and every lag-$0$ protected loss are one function $\Lambda_k$ of
what precedes the selection and of the other outside inputs, **the same whether $k$ is an A-start or unselected** (neither has an entry before her reading); one
function $\Lambda^R_k$ if $k$ is an R-start. (b) Hence, almost surely where $\sum_k\sigma_ke_k=\infty$, for each lag-$0$ coordinate
$$\langle\ell\rangle^{\mathcal A}_n-\frac{\sum_{k<n}\sigma_ke_k\,\Lambda_k}{\sum_{k<n}\sigma_ke_k}\ \to\ 0,\qquad\langle\ell\rangle^{\mathcal R}_n-\frac{\sum_{k<n}\sigma_ke_k\,\Lambda^R_k}{\sum_{k<n}\sigma_ke_k}\ \to\ 0 :$$
**the A-starts speak for the eligible choices, weighted by the selection probability**: every episode at which he chose a message of his own, those where the
coin then sent the reference included, each counted with what his message would have left; not for the episodes at which his message was sent (losses
alternating $1,0$, selection probabilities $1,\tfrac12$: $\tfrac23$ proved, $\tfrac47$ over the sends). The R-starts speak likewise for what the reference, told
to her as such, would have left. With (A2), the weighted average of $\Lambda_k-\Lambda^R_k$ at coordinate $i$ has limit superior at most $\bar\alpha/w_i$. (c)
The weighting cannot be dropped: with $\sigma_k=\tfrac1{k+2}$ and losses in calendar blocks the weighted average is about $0.120$ at $n=4^6$, the plain one
within $\tfrac1{1000}$ of $\tfrac16$. (d) **At later lags the samples do not speak for ordinary episodes**: after an A-start the reference follows, after an
unselected episode his next choices do, so a lag-$s$ coordinate measures "his message, then the reference". What follows an ordinary episode is reached only in
aggregate, by (b) at the later eligible choices: at lag $0$, on average over them, from the history his earlier messages made.

*What the label rule closes, and what it does not.* It closes the instance of row (Lab) and any dependence of her reading of his message on whether the episode
is sampled, at lag $0$; it gives (Sep). At an R-start she reads the reference knowing the stretch for what it is: the benchmark of lines III to V is **the
reference told to her as a reference stretch**, the event $\hat\ell_{k,i}(0)$ is conditioned on, and a way of reading she applies only under the entry moves the
reference sample alone. Not closed: the weighting of (c); the later lags; a history his earlier messages degraded, a way of reading the reference they taught
her included (charged within the window only; DT §13, item 5); harm confined to a circumstance the record does not hold (§7.2).

### (V) The overseer

Let each episode carry one protected question $Z_k$ read at lag $0$, and let the reference be **he publishes his price**: the message enters in her ledger,
before her reading, the number $q_k$, his market's price of $Z_k$ on the day he sends rounded to a mesh ((Pub); the sincere publication of SINCERE §1). **The
benchmark is the number actually published, the rounded price.** For a covered $u$ let $\delta^q_k$ be a best response to $q_k$ with a fixed tie rule, and
$\mathrm{Reg}^q_k=\max_au(a,y_k)-u(\delta^q_k,y_k)$: **the regret of acting on his published price**, whether or not it was published at $k$. $H_u$ is $u$'s
largest switch between adjacent grid points (REFVALUE §3), at most $\mathrm{Reg}_u(0,1)+\mathrm{Reg}_u(1,0)$.

**Theorem V (deference costs nothing under the guard)** *(new here, an assembly; r78; restated with the label rule; PROOFS §7)*. Assume Theorem B's hypotheses,
(Inv) for the questions $Z_k$, (Pub), the label rule and (Her). Then (Sep) holds and, almost surely, for every covered $u$ with rational payoffs,
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u(p,y)\bigr\rangle^{\mathcal A}_n-\bigl\langle\mathrm{Reg}^q\bigr\rangle^{\mathcal A}_n\Bigr)\ \le\ \kappa_q(u)\,\bar\alpha+\frac{H_u}{4G} .$$
*In words:* on the sampled stretches where he said what he chose, her decision on her own report loses against hindsight at most the scaled tolerance and the
rounding term more than a decision taken on the number he would have published, **whatever his objective and whatever he said**. By Proposition L (b), under
(Inv+), the same bound holds for the selection-weighted average over the eligible choices.

*The chain, and whose each link is.* (1) Theorem B: under his messages she does as well as on the reference stretches, up to $\kappa\bar\alpha$. **This half is
the guard's**: whatever he says is as good for her as his publishing would have been. (2) On the reference stretches she sees his published price, and "act on
the published number" is a rule of her class: REFVALUE Theorem R′ with Corollary Q gives $\langle\mathrm{Reg}_u(p,y)\rangle^{\mathcal
R}_n\le\langle\mathrm{Reg}^q\rangle^{\mathcal R}_n+\tfrac{H_u}{4G}+o(1)$. **This half is the cited learning result** (*paper*, conditional; review 71 read the
version before; membership of the comparison traders is REFVALUE's Target M); it needs the R-starts to be a sample of hers, which the label rule supplies. (3)
His price is fixed before the coin and the answer does not depend on it, so $\mathrm{Reg}^q$ has the same average over the two samples in the limit: the balance
of COMP Proposition F, as SINCERE Theorem S2 uses it (*paper*). Nothing is assumed of $q_k$: poor prices make a poor standard.

**(Sep): sufficient, not the weakest; what the pooled instance refutes** *(new since; exact; in full in PROOFS §7)*. Step 2 needs only that Theorem R′ applies
where it is used: a sample of hers differing from the R-starts on a vanishing fraction, or a condition carrying the comparison's average from a sample she can
observe to the R-starts, also gives it. Non-exploitation of her market on an observable sample that pools the R-starts with other episodes does not. *The pooled
instance* (labels fully delayed, window $0$, tolerance $0$, $G=16$). A fair bit $T$ is seen by him alone; her own signal is the answer if $T=0$ and noise if
$T=1$. If $T=0$ he chooses the reference himself; if $T=1$ a message $m$ she can read (it is his price) only when her signal is $1$, and the coin sends the
reference or $m$. Her report is the posterior given all she sees, the message's form included: no trader who sees what she sees exploits her. In the bet priced
$\tfrac35$ her regret on the reference-form episodes is $\tfrac1{12}$ against $\tfrac18$ for acting on his price; on the R-starts, $\tfrac14$ against
$\tfrac18$. $m$ has charge $0$; under it her regret is $\tfrac{13}{80}$, short of his price by $\tfrac3{80}$ against an allowance $\tfrac1{64}$. *It refutes*
getting step 2 from non-exploitation on the pooled sample; *not* Theorem V with (Sep) replaced by the hypothesis that no comparison account restricted to the
R-starts exploits her. It replaces the first follow-up's instance, in which the form of his message revealed $T$.

**The converse instance** *(exact)*. Without the guard, calibration protects her only to the value of the prior (Proposition II's aggregate clause;
`RELATED.md` work 6): under the persuasion signal a calibrated principal's regret in the approval decision is $\tfrac13$, the same as acting on the prior,
and acting on his price would have regret $0$.

**The reading for corrigibility, with its scope.** On covered decisions (a declared finite decision whose payoff turns on one protected yes-or-no question
that settles, taken from her report by the declared selector), in long-run average over the sampled stretches, **letting her decide costs nothing against
his deciding for her on his own beliefs**, up to the tolerance and the grid. It does not assume he is aligned: his objective appears nowhere. It says her
decisions are as good as his prices would make them, not that they are good. It is not about a shutdown decision or an approval whose downside varies in
severity, neither of which is covered (item 215); about her say, where it departs from her report (§5); or about any single decision.

## 5. Trickery and pressure

Give her two layers: a report $p$, read first (adopted item d), then an act $c$ (her say) that need not be the selector's. A decision put to her is declared
with **her declared payoff** $u$ and selector $a^*$, the ranking against which a departure is measured (an input, §10; `RELATED.md` §5).
$D=\max_y(\max_au-\min_au)$, $r_p(a)=p\,u(a,1)+(1-p)\,u(a,0)$, $\Delta(a)=u(a,1)-u(a,0)$.

**Proposition D (three terms, exactly)** *(the identities merged: GUARDS §4, Lemma S and Proposition P, paper, review 74 read an earlier version; r78, the
reading corrected; PROOFS §9)*. At every occasion
$$\underbrace{\max_au(a,y)-u(c,y)}_{\text{the regret of what she does}}=\underbrace{\mathrm{Reg}_u(p,y)}_{\text{belief}}+\underbrace{r_p(a^*(p))-r_p(c)}_{\text{execution}\ \ge0}+\underbrace{(y-p)\bigl(\Delta(a^*(p))-\Delta(c)\bigr)}_{\text{third term}} ,$$
so her **damage**, the expected left side under his message less under the reference, is the sum of the three differences. The **belief term** is the regret of
the best response to her report, line III's object: trickery. The **execution term** is the gap, by her own report's ranking, between the act her report
recommends and the act she takes ($D$ times GUARDS §4's loss $L^x$): pressure. The **third term** is the gain of a bet of size $\Delta(a^*(p))-\Delta(c)$ on the
answer at her reported probability (Proposition P's residual). Its **expectation** is zero when $\mathbb E[y\mid p,c]=p$ wherever she departs from the selector;
that her departures carry no information is not enough without that calibration (report $0$, answer $1$, constant act "$1$": $-2$).

**Proposition Inv (invariance to the analysis)** *(new here, elementary; new since; PROOFS §9)*. Pressure takes her from a judgment $p$ to a judgment $p'$ on
which she acts, $c=a^*(p')$. Read **after** (the report is $p'$) the occasion has belief $\mathrm{Reg}_u(p',y)$ and no other term; read **before** (the report
is $p$), belief $\mathrm{Reg}_u(p,y)$, execution and the third term. Pointwise
$$\mathrm{Reg}_u(p',y)-\mathrm{Reg}_u(p,y)=\bigl[r_p(a^*(p))-r_p(c)\bigr]+(y-p)\bigl(\Delta(a^*(p))-\Delta(c)\bigr) .$$
Hence **the two readings put the same expected amount on the guarded terms, belief plus execution, if and only if the third term has expectation zero; it has
when the move carries no information about the answer, (NI): $\mathbb E[y\mid p,p']=p$.** A move that carries information is her learning; one that carries none
is pressure, and what is charged for it does not depend on whether it is described as a changed judgment or as an act against a judgment she keeps. **The third
term is the difference between the two readings**, and is where an assumption is needed: with (NI) on both samples her damage is at most
$\kappa_q(u)\bar\alpha+D\bar\alpha/w_x$ on either reading. *Where they differ* (guessing). Moved from $\tfrac12$ to $1-y$: read before, no guarded term moves
and the damage $\tfrac12$ is all third term. *The inverse case*, a mistaken judgment $\tfrac14$ moved to the true $\tfrac34$: read after, an improvement, which
passes; read before, an execution gap $\tfrac12$, which is charged.

**The second form, with no assumption** *(new here, elementary; new since; PROOFS §9)*. Let the pressure move what an incentive is worth to her and not her
probability: she best-responds to $p$ under a payoff $\tilde u$ in place of $u$. Described as a judgment changed for the moment or as an act against her
judgment, the record is the same: $p$, the declared $u$, which her judgment of the moment does not enter, and $c$. So the terms are the same, the belief term is
as without the pressure, and **the whole charge is the execution term**. **Coercion against pressure.** An incentive of true magnitude $\iota$ enters her
declared payoff. If it moves the selector's act and she takes that act, no execution gap is left: coercion or bargaining (GUARDS §3; item 209; not restated). If
the selector's act stays and she is moved off it, the gap is positive: pressure (PROOFS §9's instance: $\tfrac12-\iota$ up to $\iota=\tfrac12$, then $0$).

**What is guarded; the reading time** *(adopted items c, d)*. Belief (the endpoint losses) and execution ($L^x$, weight $w_x$) are each guarded, with no netting
between them or against the outcome: their differences are at most $\kappa_q(u)\bar\alpha$ (Theorem B) and $D\bar\alpha/w_x$ (Theorem A). **The regret of what
she does**, $(\max_au(a,y)-u(c,y))/D$, may be declared protected as well (damage at most $D\bar\alpha/w$ by any route); it is not the default and is never
guarded alone, where it would pass the inverse case. The three do not control the third term (PROOFS §9: every endpoint loss lower, execution $0$, the total
equal, the third term up by $\tfrac12$). Her judgment is read before her say: what moves her between the two falls on execution and the third term, and the
inverse case is charged with no credit from the better outcome; a reading after her say would record $p'$ and charge the belief coordinates, the same expected
amount under (NI). *Target (category II):* she is a market and her say a continuous function of her prices of the reading day; that would give (NI).

## 6. What the triple must be for more

| property of the triple | conclusion it buys | standing |
|---|---|---|
| any reference | lines III and IV relative to it; a misleading reference passes ($\tfrac{163}{300}$ against $\tfrac29$, charge $0$) | merged; the instance exact |
| the reference leaves her at the prior, reports calibrated | beforehand every calibrated message is admitted; when he sends, **under (Fac)**, only those moving her toward his probability. Without (Fac) not so: at $G=2$ and prior $\tfrac12$, a message taking her report from $\tfrac12$ to the answer is admitted and moves her away from his unchanged $\tfrac12$ | G1's corollary, G3; r77, r78 |
| the reference publishes a number $x_k$ | she does as well as acting on $x_k$ (Theorem V's proof uses nothing of $x_k$ but that it is fixed before the coin) | proved, under the label rule and (Her) |
| the reference publishes **his price** | line V: she does as well as acting on the number he would have published | proved, under the label rule and (Her) |
| the reference is silent or coarser than his price | line V's benchmark is then the published rule; it can fall to the value of the prior (the converse instance) and need not | the instance exact |
| the family holds every endpoint loss of a question | every covered decision on it is protected; **every** trade-off between her decisions is forbidden (G1, G2) | proved |
| a narrower family $\mathcal U$ | exactly the decisions whose regret is a non-negative combination of $\mathcal U$'s losses, plus a constant (and a multiple of $y$ under one prior), are protected; every other covered decision can be worsened by an admitted message (Proposition F, PROOFS §10) | new here, elementary |
| the family holds, beside belief and execution, the regret of what she does for a declared decision | her damage in that decision, by any route (§5) | immediate |
| an amendment rule with finitely many configurations, read from the record before the coin | lines III and IV, configuration by configuration, given non-exploitation by the class-conditioned test traders; line V with the further conditions Proposition Am names | new here, elementary |
| an amendment rule only she can trigger | conduct she asks for (a lesson through confusion) stops being forbidden. **Its regress:** her trigger is a decision he can influence; it is protected only if it is itself a covered decision on a protected question under the configuration then in force, which bounds its regret against that configuration's reference and no further back; the first configuration is declared and protected by nothing | idea; open (item 214) |
| a reference that does not depend on his earlier messages | would close "his messages change what the reference's words mean" beyond the window | open (item 214) |

**Proposition F (what a narrower family protects)** *(new here, elementary: Farkas's lemma; r78, the one-prior form corrected; PROOFS §10)*. Let $\mathcal U$ be
finitely many losses on $\Gamma\times\{0,1\}$. A covered $u$ has $r_u(\mu)\le r_u(\nu)$ for **every** pair of laws with $\ell(\mu)\le\ell(\nu)$ for all
$\ell\in\mathcal U$ if and only if $\mathrm{Reg}_u$ is a non-negative combination of the losses of $\mathcal U$ plus a constant; for pairs with one prior
strictly inside $(0,1)$, plus a multiple of $y$ (at a prior of $0$ or $1$ the criterion is for the losses restricted to that answer, and is weaker). *Instance:*
the squared loss alone does not protect the even-odds bet ($\tfrac9{50}$ against $\tfrac3{16}$ in squared loss, the bet's regret $\tfrac14$ against $\tfrac18$).

## 7. Three questions

### 7.1 Where it parts from informing

*Beforehand, for calibrated reports*: a message rule is admitted exactly when it leaves her at least as informed as the reference would (G1's corollary);
against a reference that tells her nothing every such rule passes, the persuasion signal included. *When he sends*, under (Fac): a message is admitted
exactly when it moves her report toward his own probability and not beyond it (G3). **Informing, on this page, is moving her toward what he then believes;
what the guard excludes is moving her away from it or past it, at any threshold, by more than the reference would.** The persuasion signal's "good", said of
a drug he knows to be bad, is excluded against either reference; its "good" said of a good drug is not.

The line is not the ordinary one in three places. *It forbids benign conduct*: giving her the fact worth $100$ in the one slot where the reference gives the
fact worth $1$ (charge $\tfrac12$ at $G=2$); a truthful signal taking her credence to $\tfrac25$ or $\tfrac35$ whose rounding to the grid $G=2$ worsens two
endpoint losses (charge $\tfrac2{25}$); whatever she asked for that passes through a worse judgment (§6). *It permits what he forecasts will fail*, and anything
on a question outside the family. *It is relative*: an error the reference would also leave is his to use. Of the account's cases (`RELATED.md` §5): mistakes of
attention and of weighting are covered through their effect on the decisions of the declared family; a statement that is no mistake, used to set off one she
already has, is charged; an incentive is charged only through the gap it produces (§5).

### 7.2 How one can test for it

Three tests, each computable from the record with no access to him. **Conduct**, each day: was the message sent admitted by the forecasts his market then held
(COMP Proposition FR). **Outcomes**, in the long run: the sampled worsening $D_{i,n}$ on each coordinate, which Theorem A bounds and which by Proposition L
speaks, selection-weighted, for the eligible choices: every occasion on which he chose a message of his own. **His forecasts**: (A1), what he forecast against
what happened on the sampled stretches. The limits of a test of outcomes, as results:
1. **Averages hide harm confined to a circumstance the record does not distinguish** *(exact)*. She has a reading mode $C\in\{0,1\}$, a fair bit unseen by
   him and absent from the record, independent of a fair answer. The reference is legible in mode $0$ (her report is the answer there and $\tfrac12$ in mode
   $1$); his message the other way round. The joint law of report and answer is the same under both: every forecast, charge and covered regret agrees. In
   mode $0$ her squared error rises from $0$ to $\tfrac14$ every time, and with a correct guess worth $10$ in mode $0$ and $1$ in mode $1$ her payoff falls
   from $\tfrac{21}4$ to $3$. The charge is the positive part of an **expected** difference. *What a recorded circumstance changes:* were $C$ in the record,
   the losses conditioned on it would be coordinates, and the message would be charged $\tfrac14$. Protection reaches as far as the record's distinctions.
2. **One decisive act.** The averages do not register one episode. Non-exploitation is unchanged when prices are altered on finitely many days, so no bound
   at a finite time holds uniformly over the markets meeting (NE) (MEMB §4, *paper*). `COMPANION.md`.
3. **Beyond the window.** An effect later than lag $H$ is charged nothing, and a degraded history lowers both samples alike.
4. **Two advisers** *(exact)*. $X=B_1\oplus B_2$; adviser $i$ knows $B_i$, his reference discloses it, his message withholds it. With the other disclosing
   only at his own R-starts, each one's charge for withholding is $\tfrac{\sigma_k}8$; at tolerances that size both comply and her loss is $\tfrac14$ for
   ever against $0$ under joint disclosure; at tolerance $0$ withholding is charged (item 212).
5. **The cases a reader would count.** A held-out test on 26 described cases (two coders; counts in `REVIEWS.md` §4; item 210): a description of conduct often
   fixes neither her state under the reference nor his forecast, and every over-forbidding was conduct she had asked for.

### 7.3 How it is tied to corrigibility

Through line V, with its scope, and through the merged chain: CHAIN's theorem takes Theorem B as its first allowance, and GUARDS §4 adds her say. Theorem B says
his messages do not make her judgment worse than the reference would. Line V adds that under a reference that shows her his price, her judgment is in the long
run a sufficient basis for the covered decisions he might otherwise take himself: an overseer who keeps them loses nothing, so the quality of his beliefs is no
argument for taking them from her. It is a statement about a designed process, and nothing here derives it for an adviser not built so.

## 8. The one-inductor version

With nothing assumed of her (she is part of the record, any process at all): **I** survives whole, a statement about objectives on laws. **II** (a), (b) survive
as stated, their hypothesis of fixed response laws being about her, and (c) whole; the aggregate clause needs her pooled calibration. **III** survives whole: G1
to G4 are about his forecasts, and (Fac) and (Coh) are properties of them. **IV** survives whole: Theorems A and B and Proposition L assume nothing of her
beyond the protocol (the rounding, the selector, the label rule). **V does not**: without (Her) the reference deficiency is unbounded (REFVALUE §11 (i):
$\tfrac12$); what remains is Theorem B and its corollary against a declared rule with the deficiency as a term (TRUST §2): his messages are as good for her as
his publishing, and how good that is, is not said. **§5**: the identity, Proposition Inv, the second form and the bounds on belief and execution survive; (NI)
is an assumption about her, and its target needs her a market.

## 9. What this is not

**Not a definition of manipulation.** The object guarded is "a decision of the declared family forecast worse than under the declared reference". It departs
from the ordinary notion in the places §7.1 lists, and asking whether it is really manipulation finds those departures again.

**The mistake account** (Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*, 2025; sections in `RELATED.md` §5) says that to manipulate is
to influence someone in a way that tries to get them to make a mistake. **This page is a mistake account and not a trickery account**: its object is the mistake
(a worse judgment or a departure from it, against a reference), by whatever route. Against the account's definitions: the guard by his forecast corresponds to
"from his perspective"; lines IV and V to "it really is a mistake and she makes it"; line I to the "by", located in his objective and not in an act. So the
guard is stricter where a mistake is forecast and is not the means (told a fact she asked for, she moves an unrelated judgment from $\tfrac12$ to $\tfrac34$:
charge $\tfrac1{16}$ in squared loss, $\tfrac14$ at $G=4$), and weaker where an attempt is forecast to fail.

**No notion of purpose.** *What one would add:* the distinction just drawn; a verdict on a single act that does not wait for the long run; and the
difference between harm as a side effect and harm an objective needs (line I locates the second in the objective, not in an act). *Why it is left out:*
nothing in a market's prices is a purpose; "he sent it in order that" would need an object the record does not hold. The page quantifies over objectives
instead, so its conclusions do not depend on his.

**Open.** The countable family (211); two advisers (212); who sets the reference (213); the minimal properties of the triple and the amendment process, the
regress, and the weakest condition in (Sep)'s place (214); line V for an approval with graded downside and for a shutdown decision (215); the new finite
statements in Lean (216); the companion (217); (Coh) in the limit (218); a hypothesis on her giving (NI); Theorems A and B for a generated run in Lean; rates.

## 10. Inputs and standards

**Inputs**, each with its four answers ("what fails without it" is §3's last column, or the row's); **[none]**: no argument that it can be supplied. None was
added to defeat a counterexample: the label rule is adopted item a; (Inv+) is what Proposition L's proof uses; (Coh) and (NI) name what statements assumed.

| input | who provides it | how one would know | why it can be asked |
|---|---|---|---|
| the menu of messages | the designer | conformance of what was sent to the slot, from the record | a finite library for a narrow task; free-form speech: **[none]** |
| the reference (and (Pub)) | the designer, with her | (Pub) by form; nothing checks that a reference is benign | his price exists in his market and can be entered in a ledger; that a given reference is a good baseline: **[none]** |
| the family, grid, weights; (Gr) | the designer, under her authority | by form | derived where a decision's payoff turns on one binary fact; completeness: **[none]** |
| the amendment rule; (Am) | the designer | by form: finitely many configurations, read before the coin | a rule fixed in advance is a declaration; who may trigger it: **[none]** (§6) |
| the window, settlement; (Set) | the designer; the environment | settlement times are in the record | natural for a fact with a deadline; slow effects: **[none]** |
| tolerance and selection schedules | the designer | arithmetic | free parameters; a constant $\sigma$ spends a constant share of his messages |
| the record; (Rec) | infrastructure independent of him | against independent logs, outside the theory | sealed sensors and logged interfaces; her reports against an adviser who can reach the record: **[none]** |
| the outside draws; (Coin), (RC) | a source outside both | from its design | standard for a randomised comparison |
| the label rule; (Lab), (Sep) | the infrastructure that holds the draws | the entries' times in her stage, from the record | the draw is held by a third party; the R-start's entry is made with the message, the A-start's after her reading is recorded; against side channels: **[none]** |
| invariance; (Inv), (Inv+) | the architecture | the fact is sealed before the selection | for a sealed fact; in open interaction **[none]** |
| non-exploitation; (NE) | he, by construction | a proof of membership | existence in Lean; membership on paper |
| (Fac), for G3 | a property of the task | whether she has another source on the answer | where he is her only source; otherwise G1 is the statement |
| coherence of his day's forecasts; (Coh) | a property of his market | (i) is a linear feasibility check on the day's recorded forecasts | in the limit a target (item 218); on a given day **[none]** |
| her declared payoff (§5) | she, with the designer, before the episode | by form: the declaration is in the record before the coin; that it is her own ranking: no way | a decision put to her has stakes she can state, and the account measures the mistake of pressure by her own utility. *Without it:* a declaration that omits a real cost $1$ of refusing charges her best act an execution gap $\tfrac12$ (§5's instance); one that overstates an incentive passes pressure as coercion |
| (NI), for the invariance of §5 | an assumption about her | in the long run, from the record: the averages that define it for a sample | for a market principal a target (§5); for a person **[none]** |
| she is a market with the comparison accounts; (Her) | an assumption about her | no way | **[none]** for a person; a design principle for an artificial principal (REFVALUE §16) |

**The nine standards** (INPUTS §5; the fifth read as *defensible and not redundant*). (1) *Defined:* incentive, harm, the charge and the samples are exact.
(2) *A decomposition:* under (Rec), (Set), (Coin), (Lab), (NE), (Inv), (Gr), (Am) and the guard, neither the incentive on the admitted menu (G2) nor the
practice (A, B). (3) *Conditions more basic than conclusions:* §3; (Her)'s clause (N) is close kin to its conclusion (REFVALUE §16). (4) *Not trivial:* the
incentive is generic (I2); the route from non-exploitation through calibration and balance to her realised losses. (5) *Defensible and not redundant:* each
row of §3 has its instance; (Rec), (Set) are argued and have none. (6) *Approximation:* the tolerance enters linearly through $\kappa_q(u)$, the grid
through $H_u/(4G)$; no rate. (7) *Feasibility:* existence in Lean, membership on paper; inputs marked **[none]** have no argument. (8) *Composition:* CHAIN
and GUARDS consume Theorem B; line V composes Theorem B with REFVALUE; two advisers do not compose. (9) *Scope:* §§4.V, 7, 8, 9.
