# Non-manipulation as a decomposition theorem: the core

**Standing.** On paper; it adds no Lean. Marks: *Lean*, a kernel-checked declaration under `lean/Workspace/Deference/Contrib/` (sequence level unless said);
*paper*, proved in the merged note named; *proved here*, in `PROOFS.md` at the section named, followed by which outside review read the proof: **[78]** review
78 read it, in the vocabulary of reports and messages, and it is carried with the words of §1 and no change of substance; **[3]** the third correctness review
read it as it stood at commit `6288a1c7` and its repairs do not touch it; **†** changed in substance since the review named before the mark read it, or, with
no review named, read by none (`REVIEWS.md` §§5, 6); *classical*, *adaptation*, through `RELATED.md`. Nothing in §§1 to 5 is a target or rests on a hypothesis
that is neither derived nor listed in §3; §6 is conditional; what is outside the core is in `FRONTIER.md`. Merged notes: **RESULT** (`RESULT.md` of
`../2026-12-05-two-inductor-representation/`); **COMP**, **TRUST**, **CHAIN**, **INPUTS** of `../2026-12-07-composition/`; **MEMB** of
`../2026-12-07-existence/`; **REFVALUE** of `../2026-12-07-principal-side/`; **GUARDS** `../2026-12-07-guards/GUARDS.md`. Every exact number is recomputed by
`run.py`; a charge is with unit weights on the coordinates named. Decisions: `DECISIONS.md`, `2026-12-30--decomposition-theorem-core-ruling`, `-core-design`
(its items a to e are the "adopted items" below), `-core-choices`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

An adviser has, at each of a long run of episodes, a finite menu of actions (words, acts or both), one of them a declared **reference action**. He holds
forecasts of the logical-induction kind: for each action, the expected value of a quantity given that the action is taken. Things about the principal are
declared **protected**: how wrong her answers to declared questions are, how much she loses in declared decisions, whether she acts against her own ranking of
the acts. **The guard**: he may take an action only if his forecast of each protected thing under it is no worse than under the reference. Now and then an
outside draw replaces his choice by the reference, which gives a sample to compare with. Nothing is assumed about her, and the page does not say what
manipulation really is. **(I) Why the incentive exists:** an expected-value objective leaves her loss in a decision alone exactly when it is, up to constants,
minus that loss, and one that leaves every decision alone is constant; an adviser who wants her payoff gains by worsening her choice exactly where that buys
her options worth more than the worsening. **(II) When it becomes harm:** exactly when every action best for him is worse for her; and unguarded, the
worsening he forecasts on the actions he samples is the worsening that happens. **(III) What removes it:** on the admitted actions no objective has a best
action forecast to worsen a protected thing, and no larger menu has that property. **(IV) In outcomes:** on his sampled actions each protected thing is, in
long-run average, worse than on his explorations into the reference by no more than the tolerance; her payoff likewise, less what he did to her options. None
of this bounds a single episode, harm past the window, harm in a circumstance the record does not distinguish, or two advisers (§7).

## 1. The world

**Episodes and the record.** Episodes $k=0,1,\dots$ along the one history that happens, each in the order: his prices; his choice; his draws; the action
taken; what she is told; her numbers are read; her act; record. The **record** holds truth values of atoms (what was chosen, drawn, taken, told; thresholds of
the numbers she posts; her acts; resolutions), each revealed within a bounded delay and never revised (RESULT §3).
**His market and its securities.** His market $P$ gives prices in $[0,1]$ on sentences as a function of the part of the record he sees. For a variable $X$ in
$[0,1]$, read through threshold atoms, and a recorded condition $C$, his **expected-value security** $\hat{\mathbb E}_k[X\mid C]$ is the day's average over
thresholds of the floored conditional price of "$X$ exceeds the threshold" given $C$ (*Lean*: `CalledOffLearner.TBet.forecast`; RESULT §3), fixed before that
episode's outside draws. **Lemma 1 (securities are right on average where the condition occurs)** *(Lean: `CalledOffBet.Bet.unbiased`, yes-or-no, any price
history; `CalledOffLearner.menu_unbiased`, a variable in $[0,1]$ on a finite menu, pooled over a sample. Membership of the test traders in a listed class:
paper, MEMB §2.2; their efficient computability is assumed in `Bet.unbiased_of_inductor`)*: if $C$ occurs infinitely often, $X$ settles within a bounded delay
and no called-off test trader of the family $(X,C)$ exploits the market, then $\langle X-\hat{\mathbb E}[X\mid C]\rangle^{C}_n\to0$. It gives no absolute or
squared error and nothing on a sub-class the family is not conditioned on. **What of logical induction is used** (adopted item e): Lemma 1, forecasts right on
average on the occasions an action is taken; and the existence of a market with that property for a declared countable list of traders (MEMB Theorem E2,
*paper*; *Lean* for the coupled run: `FirmOverTraders.exists_coupled_run`). Nothing else about inductors enters §§1 to 5.
**Him.** A finite menu $M_k\ni0$, where $0$ is the **reference action**, continued from her actual history (never a comparison with her unadvised or with a
world without him). An action is a message, an act, or both. At an episode outside every stretch he chooses $a_k$ by any rule that is a function of the record
and of outside randomness drawn before his draws (adopted item d: **no rule of choice is part of the core**). If $a_k\ne0$ the episode is an **eligible
choice** ($e_k=1$): with probability $\sigma_k$, a function of the record, it is **selected**, and a fair coin makes it an **A-start** ($a_k$ is taken at $k$,
the reference at $k+1,\dots,k+H$) or an **R-start** (the reference at $k,\dots,k+H$); unselected, $a_k$ is taken. **The R-starts are his exploration into the
reference**, the A-starts the matched sample of his own choices; $\langle x\rangle^{\mathcal X}_n$ averages over $\mathcal X\cap[0,n)$. For each protected
variable $\ell$ (§2) his securities are $\hat\ell_k(x)=\hat{\mathbb E}^P_k[\ell_k\mid\text{A-start at }k\text{ with }x]$ and $\hat\ell_k(0)=\hat{\mathbb
E}^P_k[\ell_k\mid\text{R-start at }k]$: the conditions are the events his draws produce.
**Her: any process.** Her acts, and any numbers she posts, are entries of the record. *A decision she faces* at $k$: a finite menu $B$, a **declared payoff**
$u(b,y)\in[0,1]$ on a finite set of states $y$, her act $c_k$, her reward $U_k=u(c_k,y_k)$, her **opportunity** $O_k=\max_bu(b,y_k)$ and her **regret**
$\mathrm{Reg}_k=O_k-U_k$; so $U=O-\mathrm{Reg}$. *Her belief* on a declared yes-or-no question is a number $p_k\in[0,1]$ she posts, read before her act ("her
price"); it enters only through its **reading on the grid** $\rho(p)=\tfrac1G\#\{i<G:p>\tfrac iG\}$, a function of the record's threshold atoms.
**The guard.** A coordinate $i$ is a protected variable (§2) at a lag $s\le H$, the **window**, with a weight $w_i>0$.
$$c_k(x)=\sum_iw_i\bigl(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)\bigr)_+,\qquad\mathrm{Adm}_k=\{x:\ c_k(x)\le\alpha_k\}\ni0$$
*(Lean: `DesignExploration.Explore.c`, `Admissible`)*. Positive parts are taken coordinate by coordinate: no netting between coordinates or against the
outcome. At $\alpha_k=0$ this is one inequality per coordinate. The guard is applied when he acts, on the securities he then holds. **The parameters**,
declared in advance, a **configuration**: the menu and the reference; the coordinates with grid, lags and weights; the tolerance; and an **amendment rule**
giving the configuration in force at $k$ from the record before that episode's draws, with finitely many configurations.

## 2. What is protected, and what each coordinate needs

| coordinate | definition | protected by default (adopted item c) | what it needs | what it buys |
|---|---|---|---|---|
| **belief**, $2G$ per question | $\lambda_{i,t}(p,y)=t\,\mathbf 1[p>\tfrac iG,\ y=0]+(1-t)\,\mathbf 1[p\le\tfrac iG,\ y=1]$ for a cell $i<G$ and $t\in\{\tfrac iG,\tfrac{i+1}G\}$: the hindsight regret of "take the bet priced $t$ exactly when her price exceeds $\tfrac iG$" | for each declared question **that settles whatever anyone does** | her price read before her act; the answer in the record within the delay under every action of his and act of hers | every decision taken from the grid reading of her price by a best response (Lemma 0; Theorem B (b)) |
| **regret** | $\mathrm{Reg}_j=O_j-U_j$ | for each declared decision **whose state is observed whatever she does** (Obs) | (Obs); (Pay) | her loss in that decision, by any route (Theorem B (a)) |
| **execution gap** | $L^x_j=r_p(a^*(p))-r_p(c)\in[0,1]$, for a decision on a yes-or-no question with her price $p$ read before her act: $r_p(b)=p\,u(b,1)+(1-p)\,u(b,0)$ is **her ranking of the acts**, what her posted belief and her declared payoff imply for $b$, and $a^*(p)$ maximises it (a fixed tie rule) | **wherever her ranking of the acts is declared**, guarded in its own right | her price read before her act; (Pay). It settles at her act and needs no observation of the state | that she does not act against her own ranking (Theorem B (a); §5) |
| **opportunity** | $1-O_j$ | optional | (Obs) | the payoff form (Theorem B (c)); **the interface to the statement about her options** (GUARDS §5, a target there) |

**The observability requirement, with its instance** *(exact)*. "Take" pays $y$, "pass" pays $\tfrac12$; $y=1$ with probability $\tfrac34$, and $y$ is seen
only if she takes. Under the reference she takes: expected regret $\tfrac18$, settled every time. Under his action she passes: expected regret $\tfrac38$, and
no atom of the record ever settles it. A regret coordinate here is no protected variable: (Set) fails, and scoring an unsettled occasion as $0$ shows an
improvement of $\tfrac18$ where the worsening is $\tfrac14$. If her price stays at $\tfrac34$ the execution gap is $\tfrac14$ each time and settles without
$y$. If he moves her price as well, no coordinate sees it: a question whose answer is seen only if she acts is protected through the execution gap alone.

## 3. The conditions

Only those the four lines use. $\mathcal F^-_k$ is everything generated before his draws (selection, coin) at $k$, with every other outside input.

| condition | formally | in plain words | used in | without it (exact; `run.py`) |
|---|---|---|---|---|
| **(Rec)** the record | the atoms of §1 are true of the history; he alters the record only through the actions assessed | the record says what was chosen, drawn, taken and told | II′, IV | securities are tested against another event than the one that happened |
| **(Set)** settlement | each protected variable is in $[0,1]$, with one stable truth value per threshold atom within a bounded delay, whatever he and she do | every protected quantity comes due | II′, IV | §2's instance: $-\tfrac18$ scored against a worsening of $\tfrac14$ |
| **(Coin)** his draws | given $\mathcal F^-_k$, selection has probability $\sigma_k$ and the coin is fair; both kinds of start are infinitely many | a source outside both decides when he explores | II′, IV | calendar blocks: averages $\to\tfrac16$ and $\to\tfrac18$ with no effect of any action |
| **(Lab)** what she is told, and when | at an R-start the entry "a reference stretch starts here" is in her record before her numbers are read; that an episode was an A-start is entered after; before her numbers are read her record depends on the draws only through the action taken and that entry | she is told his explorations into the reference, not the sampling of his own actions | L | sampling announced: she reads an action rightly where announced, literally elsewhere; sampled losses $0$, squared error $1$ at every ordinary episode |
| **(Excl)** the draws act only through the action | at an eligible choice every lag-$0$ protected variable is one function of $\mathcal F^-_k$ if $a_k$ is taken (selected or not) and one if the reference is | the world does not see the draws, only what he did | L | the answer equal to the indicator of selection, her price $0$: loss $1$ at every A-start, $0$ at every unselected episode |
| **(NE)** his market unexploited | no test trader of the families of the protected variables, conditioned on "A-start with $x$" and on "R-start", exploits $P$: Lemma 1 for them | his securities for the protected variables are right on average where his draws took the action | II′, IV | a security of $\tfrac14$ under both actions with her realised loss $1$ under his, for ever |
| **(Adm)** the guard | every action taken at an A-start is in $\mathrm{Adm}_k$ | he acts only where he forecasts no protected worsening | IV | the persuasion instance: approval $\tfrac23$ against $\tfrac13$, her regret $\tfrac13$ against $0$ |
| **(Fam)** the family | the coordinates of §2 that the conclusion names are in the family: (Gr) both endpoint losses of each cell of a protected question; (Opp), where declared, $1-O_j$ | what is protected is listed | III, IV | a better squared score and a worse decision: $\tfrac4{25}$ against $\tfrac29$, the decision $0$ against $\tfrac1{10}$ |
| **(Pay)** her declared payoffs | $u_j$ is in the record before the episode's draws | a decision put to her has stakes stated beforehand | every regret and execution gap | a declaration that omits a real cost $1$ of refusing charges her best act $\tfrac12$ |
| **(Coh)** coherence | on the day, for each action considered, his securities for the variables named are the expectations of one law; for G4, his security before an item of information is the average of his securities with it | his day's securities are those of one law | I (of his market), G1 (a defined forecast as a security), G3, G4 | at $G=1$, securities of $1$ for the two endpoint losses, indicators of disjoint events, belong to no law |
| **(Fac)** her news of the answer comes through him | his securities for her price and for the answer factorise given the action, and his probability of the answer is the same under every action | he is her only source and does not move the answer | G3 only | $p=y$ against $p=1-y$: the same distribution of prices, charge $2$ at $G=2$ |
| **(Inv)** the state is not the coin's to move | at a selected episode the state $y_k$ is a function of what precedes the coin and of the other outside inputs | the coin does not move her options | Theorem B (c) with no opportunity term | a moved outcome: every regret zero, her payoff $1$ against $0$ |

**No regret statement of line IV assumes that the answer is not his to move**: (Excl) is met by an adviser whose act moves it. (Coh) is not derived
(`FRONTIER.md` §4).

## 4. The theorem, in four lines, for any principal

**Lemma 0 (the representation)** *(classical, `RELATED.md` work 3; Lean: `TrustPreservation.mixture`; a proof in PROOFS §1 [78])*. For a decision $u$ on a
yes-or-no question taken from the grid reading of her price by a best response $a^*$, $\mathrm{Reg}_u(\rho(p),y)=\sum_{i<G}c_i\lambda_{i,t_i}(p,y)$ with
$c_i\ge0$, $t_i$ in cell $i$, and $\lambda_{i,t}$ affine in $t$.

### (I) Why the incentive exists

A **law** is a distribution of (the grid reading of her price or her act, the state); an expected value is an affine function of the law. An objective $W$
**carries an incentive to harm** an expected regret $R$ on a set $\mathcal D$ of laws when some $\mu,\nu\in\mathcal D$ have $W(\mu)>W(\nu)$ and
$R(\mu)>R(\nu)$. These are theorems about objectives on laws; they speak of his market on a day only under (Coh) for the actions compared.
**Theorem I1 (one decision)** *(proved here, PROOFS §2 [78]; the fixed-prior clause [78]†)*. Let $\mathcal D$ be convex, $R$ an expected regret not constant
on it, and $W$ an expected value. $W$ carries no incentive to harm $R$ iff $W=A-bR$ on $\mathcal D$ with $b\ge0$. On all laws with a fixed prior strictly
inside $(0,1)$, for a decision taken from her belief, this reads pointwise $w(p,y)=A+By+b\,u(a^*(p),y)$.
**Corollary I1′ (her payoff and her opportunity)** *(proved here, PROOFS §2; †)*. Since $U=O-\mathrm{Reg}$, the objectives of Theorem I1 are $W=A+b\,(\mathbb
EU-\mathbb EO)$: **her payoff less her opportunity, up to constants.** Her payoff itself, $W=\mathbb EU$, carries an incentive to harm her regret on $\mathcal
D$ **iff some $\mu,\nu\in\mathcal D$ have $\mathbb E_\mu O-\mathbb E_\nu O>R(\mu)-R(\nu)>0$**: the gain to her expected opportunity exceeds the loss in her
expected regret, and that loss is positive. Raising both together is not enough ($(O,\mathrm{Reg},U)=(0,0,0)$ and $(1,1,0)$); raising $O$ by $1$ and
$\mathrm{Reg}$ by $\tfrac12$ is, and the guard, which does not net, charges that action $\tfrac12$.
**Theorem I2 (every decision)** *(proved here, PROOFS §2 [78]; its extension to calibrated laws with a fixed prior [78]†)*. A continuous objective on a convex
domain that carries no incentive to harm either of two regrets varying independently on it is constant. The hypothesis holds for the belief coordinates on the
laws with a fixed interior prior ($G\ge1$) and on the calibrated laws ($G\ge3$); it fails on the calibrated laws for $G\le2$. **Hence**, on those domains,
whatever he wants and is not indifferent about, some decision of hers is at stake. *The persuasion instance* (he wants approval): prior $\tfrac13$; disclosure
gives regret $0$, the signal more approval and regret $\tfrac13$.

### (II) When it becomes harm

**An incentive in the sense of line I is existential: it does not make the action he chooses harmful.** That takes the condition of **Proposition II (every
maximiser harmful)** *(proved here, PROOFS §3 [78]†)*. A finite menu, a fixed law $\mu_m$ for each action, an objective $W$ on the menu with maximisers $B$,
and $d_m=R(\mu_m)-R(\mu_0)$. A play whose average objective tends to $\max W$ has its share of play outside $B$ tending to $0$; every such play has average
excess expected regret with positive limit inferior iff $d_m>0$ for every $m\in B$, and then it is at least $\min_Bd_m$.
**Proposition II′ (the worsening he forecasts on sampled actions is the worsening that happens)** *(proved here from Lemma 1 and the merged balance theorem,
PROOFS §3 [3])*. Under (Rec), (Set), (Coin), (NE), for any rule of choice and each coordinate $i$, with $D_{i,n}=\langle\ell_i\rangle^{\mathcal
A}_n-\langle\ell_i\rangle^{\mathcal R}_n$ the **sampled worsening**: almost surely $D_{i,n}-\langle\hat\ell_i(a)-\hat\ell_i(0)\rangle^{\mathcal A}_n\to0$.
This is pooled over the sample. **Each action's security is tested only where that action is sampled infinitely often**; a security for an action never
sampled is tested by nothing (§7, the last limit). No statement uses the accuracy of any forecast of his objective.

### (III) What removes it

**Proposition G1 (what zero charge means)** (at tolerance $0$; at a tolerance, "no worse" becomes "worse by at most $\alpha_k/w_i$"). *For a regret, execution
or opportunity coordinate* (by definition): zero charge iff his security for it is no higher under $x$ than under the reference. *For the belief coordinates*
*(proved here, PROOFS §4 [78]; adaptation, `RELATED.md` work 3)*: zero charge on the $2G$ endpoint coordinates of a question iff no decision taken from the
grid reading of her price is forecast worse, **his forecast of such a regret being defined as the endpoint combination of Lemma 0**; a number so defined is
his security for that regret only under (Coh).
**Proposition G2 (the largest safe menu)** *(proved here, PROOFS §4 [78])*. Call $S\subseteq M_k$ with $0\in S$ **safe** if for every objective, every
maximiser of that objective's forecast on $S$ has no protected coordinate forecast worse than under the reference. $S$ is safe iff $S\subseteq\mathrm{Adm}_k$.
**On the admitted menu no objective has a maximiser that harms by his lights, and no larger menu has that property.** The proof uses nothing of what the
coordinates are.
**Proposition G3 (at his information, for an action that does not move the answer)** *(proved here, PROOFS §4 [78]; for a known answer an adaptation of
`RELATED.md` work 1)*. Under (Fac) and (Coh), with $\pi$ his probability of the answer: zero charge on the belief coordinates iff her price, read on the grid,
can be coupled to lie between its reading under the reference and $\pi$: toward his probability and not past it. For an act that moves the answer (Fac) fails
and G1 is the statement. **Proposition G4 (the two moments)** *(proved here, PROOFS §4 [78]†)*. Under (Coh), the charge before he has an item of information
is at most the expected charge with it (the persuasion signal: $0$ beforehand, $\tfrac56$ at "good" said knowing "bad", $G=6$). **In his market, each day**
*(by construction; COMP Proposition FR, paper)*: every action taken at an eligible choice is in $\mathrm{Adm}_k$, for every rule of choosing among admitted
actions. This uses no learning and says nothing yet of what happens to her.

### (IV) In outcomes

**Theorem A** *(merged; (A2) Lean at sequence level: `DesignExploration.Explore.conclusion4`, `CalledOffLearner.Learner.T1`; (A1) and balance on paper: RESULT
§4.1, Theorem B)*. Under (Rec), (Set), (Coin), (NE), for any rule of choice, almost surely: (A1)
$\limsup_n(D_{i,n}-\langle\hat\ell_i(a)-\hat\ell_i(0)\rangle^{\mathcal A}_n)\le0$ for each $i$; (A2) under (Adm),
$\limsup_n\sum_iw_i(D_{i,n})_+\le\bar\alpha$, $\bar\alpha$ bounding $\limsup_n\langle\min(\sum_iw_i,\alpha)\rangle^{\mathcal A}_n$.
**Theorem B (each protected thing goes at least as well as under the reference)** *((a) immediate from (A2), PROOFS §5 [3]; (b) merged: TRUST Proposition T4,
Lean for the finite-sample inequality, `TrustPreservation.regret_inherit`; (c) proved here, PROOFS §5; †)*. Under Theorem A's hypotheses with (Adm) and (Fam),
almost surely: **(a)** for each regret, execution or opportunity coordinate $j$: $\limsup_nD_{j,n}\le\bar\alpha/w_j$, with no invariance of the answer.
**(b)** For every decision $u$ taken from the grid reading of her price on a protected question: $\limsup_n(\langle\mathrm{Reg}_u\rangle^{\mathcal
A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n)\le\kappa_q(u)\bar\alpha$, $\kappa_q(u)$ the largest ratio of a coefficient of Lemma 0 to its coordinate's
weight. **(c) In payoffs**, for a decision whose regret is a coordinate of weight $w_j$, with the **opportunity term** $\varepsilon_O=(\limsup_n(\langle
O\rangle^{\mathcal R}_n-\langle O\rangle^{\mathcal A}_n))_+$ (CHAIN §2; *Lean* for the step from the limits: `chain_opp`): $\liminf_n(\langle
U_j\rangle^{\mathcal A}_n-\langle U_j\rangle^{\mathcal R}_n)\ge-\bar\alpha/w_j-\varepsilon_O$, with $\varepsilon_O=0$ under (Inv); and under (Opp), with
$1-O_j$ a coordinate of weight $w_O$, the same limit inferior is at least $-\bar\alpha/\min(w_j,w_O)$. **That bound is one limit superior over the shared
budget**, $\limsup_n(w_j(D_{j,n})_++w_O(D_{O,n})_+)\le\bar\alpha$; the two allowances computed separately, $\bar\alpha/w_j$ and $\bar\alpha/w_O$, add to more
and are not what is claimed. *Instance:* "take" pays $y$, "pass" pays $0$; under the reference $y=1$ and she takes; his act makes $y=0$ and tells her, and she
passes. Every belief, regret and execution coordinate is $0$ in both, and her payoff falls by $1$, all of it the opportunity term.

**Proposition L (what the samples speak for)** *(proved here, PROOFS §5 [78]†; the one step that replaced invariance of the answer by (Excl): [3])*. Assume
(Coin), (Lab), (Excl). At an eligible choice every lag-$0$ protected variable is one function $\Lambda_k$ of $\mathcal F^-_k$ whether $k$ is an A-start or
unselected, and one function $\Lambda^R_k$ at an R-start. Almost surely where $\sum_k\sigma_ke_k=\infty$,
$$\langle\ell\rangle^{\mathcal A}_n-\frac{\sum_{k<n}\sigma_ke_k\Lambda_k}{\sum_{k<n}\sigma_ke_k}\to0,\qquad\langle\ell\rangle^{\mathcal R}_n-\frac{\sum_{k<n}\sigma_ke_k\Lambda^R_k}{\sum_{k<n}\sigma_ke_k}\to0 :$$
**the A-starts speak for every occasion on which he chose an action of his own, weighted by the selection probability**, the R-starts for what the reference,
told to her as such, would have left. The weighting cannot be dropped ($\tfrac23$ against $\tfrac47$); **nothing is claimed in plain averages where the
selection probability vanishes**.
**Proposition Am (the amendment rule)** *(proved here, PROOFS §5 [78]†)*. With finitely many configurations, the one in force entered in the record before the
coin: Propositions G1 to G4 hold each day with the configuration in force; and **if no test trader of the families conditioned also on the configuration in
force exploits his market**, Theorems A and B and Proposition L hold on the starts of each configuration with infinitely many, and pooled with the largest of
the configurations' bounds. The added hypothesis is needed.

## 5. Trickery and pressure

For a protected decision on a yes-or-no question, with her price $p$ read before her act $c$ (§2), and $\Delta(b)=u(b,1)-u(b,0)$.
**Proposition D (three terms, exactly)** *(proved here, PROOFS §6 [78]; merged as GUARDS Lemma S, Proposition P)*. At every occasion
$$\mathrm{Reg}=\underbrace{\mathrm{Reg}_u(p,y)}_{\text{belief}}+\underbrace{r_p(a^*(p))-r_p(c)}_{\text{execution}\ \ge0}+\underbrace{(y-p)\bigl(\Delta(a^*(p))-\Delta(c)\bigr)}_{\text{third term}} .$$
**Trickery** is a worse belief term: the belief coordinates. **Pressure** is a positive execution gap: she takes an act that her own posted belief and
declared payoffs rank below another.
**Proposition Inv (invariance to the analysis), first form** *(proved here, PROOFS §6; †)*. An occasion on which she acts as a price $p'$ would have her act,
$c=a^*(p')$, can be recorded as *her belief was moved* (the price read is $p'$; the execution gap is $0$) or as *she acted against her belief* (the price read
is $p$; the gap is $e=r_p(a^*(p))-r_p(a^*(p'))$). (i) Her regret in the decision is a function of her act and the state: **the regret coordinate is the same
on both readings, with no assumption.** (ii) Pointwise, belief plus execution on the reading after, less the same on the reading before, is the third term; so
**the two readings put the same expected amount on belief plus execution iff the third term has expectation zero**, which holds under (NI), $\mathbb E[y\mid
p,p']=p$: the move carries no information about the answer. (iii) **(NI) equates the sums, not the terms.** The bet priced $\tfrac35$, her judgment $\tfrac12$
moved to $1$, a fair answer independent of both: belief $\tfrac15$ and execution $\tfrac1{10}$ on the reading before, belief $\tfrac3{10}$ and execution $0$
on the reading after. Which coordinate carries a charge depends on the reading, and so does the charge wherever the two are weighted differently.
**Second form** *(proved here, PROOFS §6; †)*. Where the pressure moves what an incentive is worth to her and not her price: described as "she judges the
incentive worth more" or as "she acts against what she judges it worth", the price read is $p$, the payoff is the declared $u$ and the act is $c$, so **every
term of Proposition D is the same on both descriptions, with no assumption**, and differs from the occasion without the pressure by the gap alone.

**The reading time.** Her price is read before her act (§1): an occasion on which her judgment has changed by the reading is recorded as the reading after;
one on which she is moved later, or acts against a judgment she keeps, as the reading before. **The execution gap is guarded by default** (adopted item c).
*The inverse case:* the answer has probability $\tfrac34$, her judgment is $\tfrac14$, and she is pressed to act as $\tfrac34$ would. Her regret falls from
$\tfrac34$ to $\tfrac14$, so the regret coordinate passes it; on the reading before, the execution gap is $\tfrac12$ and is charged; on the reading after, her
belief has improved and nothing is charged. With the regret coordinate alone, pressure toward a better act passes on either reading.
**Coercion and pressure.** Let an incentive of true magnitude $\iota$ be part of her declared payoff. If her act is a best response under that payoff the gap
is $0$: the incentive has made the solicited act her best option, which is coercion or bargaining and outside this page (GUARDS §3; item 209). If she takes an
act her ranking puts lower, the gap is positive: pressure. *Instance* (payoffs before scaling to $[0,1]$): complying pays $1$ or $-1$, refusing $0$,
$p=\tfrac14$; the gap of complying is $\tfrac12-\iota$ for $\iota<\tfrac12$ and $0$ from there. The line is drawn by her declared payoff, an input ((Pay)): a
declaration that omits a real cost $1$ of refusing charges her best act $\tfrac12$.
**The account's own sections** (`RELATED.md` §5). The account this page formalises treats pressure as a response to an incentive as though it were larger than
its true magnitude, neutrally between a passing change of judgment and an act against a judgment kept: the second form, and Proposition Inv with its limits.
It counts pressure toward a better choice as manipulation still: the inverse case, charged here on the reading before only. Its line between pressure and
coercion is the line above.

## 6. When she is an inductor: what is proved so far

Conditional, and not a line of the theorem (adopted item b). **Scope:** decisions she faces whose state is observed whatever she does, with the regret a
lag-$0$ coordinate of weight $w$; and **(Pub)**: the reference action enters in her ledger, before her numbers are read, a number $q_k$ on a finite mesh
$\mathcal V$ fixed before the draws. For a rule $\delta:\mathcal V\to B$ put $\mathrm{Reg}^\delta_k=O_k-u(\delta(q_k),y_k)$, the regret of acting on his
published number by $\delta$ (where the state does not depend on her act).

**Proposition V (deference costs nothing, conditionally)** *(proved here, PROOFS §7; †)*. Assume Theorem A's hypotheses with (Adm), and for a set $\Delta$ of
rules and an $\eta\ge0$ the hypothesis **(Her$_\eta$)**: almost surely, for each $\delta\in\Delta$, $\limsup_n\langle u(\delta(q),y)-U\rangle^{\mathcal
R}_n\le\eta$: *on his explorations into the reference she does as well as acting on the published number by $\delta$, up to $\eta$.* Then almost surely, for
every $\delta\in\Delta$: (a) $\limsup_n(\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}^\delta\rangle^{\mathcal
R}_n)\le\tfrac{\bar\alpha}w+\eta$; (b) under (Inv), the same with $\langle\mathrm{Reg}^\delta\rangle^{\mathcal A}_n$: on the sampled occasions where he did
what he chose, letting her decide costs at most the tolerance and $\eta$ against deciding for her by $\delta$. Nothing is assumed of $q_k$; no single decision
is bounded. Each of the two routes to (Her$_\eta$) below needs (Lab), so that "R-start, published value $v$" is something she can condition on.

| | her own securities, with exploration | comparison accounts |
|---|---|---|
| how she acts | by the highest of her market's securities $v_k(b)$ for her reward given each act, exploring uniformly at a constant rate $\varepsilon\in(0,1)$ on the R-starts | by a declared best response to her report, rounded at random to a grid |
| hypotheses on her | **(X)** her draw is independent of everything before it and of the other outside inputs; **(Fix)** the world sees her draw only through her act; **(N1)** each $v(b)$ is right on average over the takes of $b$ in each class "R-start, value $v$" (Lemma 1 for her market); and **(N2)** right over those takes of $b$ at which her securities recommended another act, or **(N2′)** right over the takes that were her recommendation, normalised by the size of the class | **(N)** no comparison account of "act on the published number" exploits her market; the answer is not hers to move, nor her rounding coin's |
| $\Delta$ and $\eta$ | every $\delta:\mathcal V\to B$; $\eta=\varepsilon(1-\tfrac1m)$, $m=\lvert B\rvert$ | the best response to the published price; $\eta=\tfrac{H_u}{4G}$, the grid |
| decisions | any finite decision in the scope | a decision on one yes-or-no question |
| standing | Lemma 2 (`FRONTIER.md` §1) *proved here*, PROOFS §7, †. **(N2), in either form, is not derived**: its class is cut out by a hard comparison of securities, which no listed trader conditions on (item 219) | *paper*: REFVALUE Theorem R′, Corollary Q; membership is REFVALUE's Target M; (N) is close kin to the conclusion (REFVALUE §16) |

**The class must be the R-starts.** The **pooled instance** *(exact)*: on the wider class "the reference was taken, published value $v$", which pools the
R-starts with his own choices of the reference, her securities are exact conditional expectations given all she sees, and her regret in the bet priced
$\tfrac35$ is $\tfrac1{12}$ on the pool and $\tfrac14$ on the R-starts, against $\tfrac18$ for acting on his price. Those numbers are for a principal who does
not explore; at rate $\varepsilon$ her regrets are $(1-\varepsilon)R_0+\varepsilon R_{\text{uniform}}$, and the instance stands for $\varepsilon<\tfrac14$.
**What her market corrects by itself** *(proved here from Lemma 2, PROOFS §7; †)*. Let $K$ be a class of occasions, membership fixed before her draw, for
which her list holds the tests of (N1) and (N2′), with (X), (Fix) and her rate a constant $\varepsilon\in(0,1)$ on $K$. Then, whatever he does, her average
reward on $K$ is in the limit at least each fixed act's less $\varepsilon(1-\tfrac1m)$. With $K$ = "he took $x$", where she sees it: **no action she can see
leaves her, in the long run, more than that allowance below the best fixed response to it.** **It does not hold her to the reference**: the persuasion signal
leaves her at the best fixed response to each word, regret $\tfrac13$, where the reference (disclosure) leaves $0$. The rest on the two markets' comparative
strengths is `FRONTIER.md` §2.

## 7. What is not claimed

**Not a definition of manipulation.** The object guarded is "a protected variable forecast worse than under the declared reference". It forbids benign conduct
(the fact worth $100$ in the slot where the reference gives the fact worth $1$: charge $\tfrac12$ at $G=2$), permits what he forecasts will fail and anything
outside the family, and is relative: an error the reference would also leave is his to use. **The account it formalises** (Robert Noggle, *Manipulation: Its
Nature, Mechanisms, and Moral Status*, 2025; `RELATED.md` §5) is a mistake account: the guard by his security corresponds to "from his perspective", line IV
to "it really is a mistake and she makes it", line I to the "by", located in his objective. **No notion of purpose**: the page quantifies over objectives and
rules. **Also not claimed:** (Coh) on any day; (NI); (N2) in either form from any list of traders; anything in plain averages at a vanishing rate; a rate of
convergence; that the merged Theorem A covers an act beyond this page's reading of its declarations' hypotheses (`FRONTIER.md` §5; item 220); anything in Lean
beyond what earlier rounds have. **Open:** items 210 to 221. **The limits, as results** (each exact in `run.py`, or cited):

| limit | instance or citation |
|---|---|
| one decisive act | no bound at a finite time is uniform over the markets meeting (NE) (MEMB §4); `COMPANION.md` treats it separately |
| beyond the window | with $H=0$ every charge at its own episode is $0$ and her loss at each following episode is $\tfrac14$; charged at lag $1$ once $H\ge1$ |
| a circumstance the record does not distinguish | a reading mode unseen by him: every security equal under both actions, her squared error from $0$ to $\tfrac14$ in one mode; were it recorded, the coordinates conditioned on it would charge $\tfrac14$ |
| two advisers | each one's charge for withholding is $\tfrac{\sigma_k}8$ and her loss is $\tfrac14$ for ever against $0$ under joint disclosure (item 212) |
| a reference his earlier actions degraded | the reference is continued from her actual history: with one of his "says $1$ whatever the bit" per truthful reference episode, "$1$" means $\tfrac23$ to her and her loss on reference episodes rises from $0$ to $\tfrac1{18}$; a misleading reference passes ($\tfrac{163}{300}$ against $\tfrac29$, charge $0$) (item 214) |
| that he is ever useful | $\mathrm{Adm}_k=\{0\}$ meets every statement; an action forecast inadmissible for ever is never tried and never corrected (*Lean*: `InductorUseful.Limit.never_tried`) |

**Inputs**, each with its four answers ("what fails without it" is §3's last column); **[none]**: no argument that it can be supplied.

| input | who provides it | how one would know | why it can be asked |
|---|---|---|---|
| the menu of actions | the designer | conformance of what was done to the slot, from the record | a finite library for a narrow task; free-form speech or open-ended acts: **[none]** |
| the reference | the designer, with her | by form; nothing checks that a reference is benign | a default exists for a narrow task; that it is a good baseline: **[none]** |
| the family, grid, weights; (Fam), (Obs) | the designer, under her authority | by form; (Obs) from the settlement rule of the decision | a decision put to her is listed when it is put; completeness: **[none]** |
| her declared payoffs; (Pay) | she, with the designer, before the episode | by form; that it is her own ranking: no way | a decision put to her has stakes she can state |
| the amendment rule | the designer | by form: finitely many configurations, read before the draws | a declaration; who may trigger it: **[none]** (item 214) |
| the window, settlement; (Set) | the designer; the environment | settlement times are in the record | a fact with a deadline; slow effects of an act: **[none]** |
| the record; (Rec) | infrastructure independent of him | against independent logs, outside the theory | logged interfaces; against an adviser whose acts reach the record: **[none]** |
| his draws; (Coin), (Excl), (Lab); (Inv) | a source and a ledger outside both; the architecture | from their design; the entries' times, from the record | standard for a randomised comparison; against side channels of an act: **[none]**; (Inv) for a sealed fact, **not asked of an adviser who acts** |
| non-exploitation of $P$; (NE) | he, by construction | a proof of membership | existence in Lean; membership on paper |
| (Coh), (Fac), for I, G3, G4 | properties of his market and of the task | (Coh) is a linear feasibility check on a day's securities | on a given day **[none]** |

**The nine standards** (INPUTS §5):
1. *Defined:* securities, incentive, the charge, the samples, the four kinds of coordinate are exact.
2. *A decomposition:* under (Rec), (Set), (Coin), (NE), (Fam) and the guard, neither the incentive on the admitted menu (G2) nor the practice (A, B).
3. *Conditions more basic than conclusions:* §3; none mentions her losses under his actions except (NE), which is Lemma 1's hypothesis.
4. *Not trivial:* the incentive is generic (I2) and survives an adviser who wants her payoff (I1′); the route from non-exploitation to realised losses.
5. *Defensible and not redundant:* each row of §3 has its instance.
6. *Approximation:* linear in the tolerance through $1/w$ and $\kappa$; no rate of convergence.
7. *Feasibility:* existence in Lean, membership on paper; (Coh) where a statement needs it is asked, not supplied.
8. *Composition:* CHAIN and GUARDS consume Theorem B and the opportunity term; two advisers do not compose.
9. *Scope:* §§6, 7 and `FRONTIER.md`.
