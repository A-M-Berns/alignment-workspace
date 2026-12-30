# Non-manipulation as a decomposition theorem, on expected-value securities: two markets that choose by expected value with exploration, an adviser who acts

**Standing.** On paper; it adds no Lean. Each statement carries a mark. *Lean*: a kernel-checked declaration under `lean/Workspace/Deference/Contrib/`, named
(sequence level unless said). *Paper*: proved in the merged note and section named. *Proved here*: in `PROOFS.md` at the section named, read by nobody outside.
*Unchanged*: the statement and proof are those of `PROOFS-LAWS.md` at the section named (outside review 78 read that file before its corrections; `REVIEWS.md`
§5), with the reading of its words given in §1's dictionary. *Classical*, *adaptation*, *cited*: through `RELATED.md`. *Target*: to be proved; nothing rests on
one. Merged notes by short name: **RESULT**, **READING**, **PAIR** (`RESULT.md`, `READING.md`, `TWOINDUCTOR.md`) of `../2026-12-05-two-inductor-representation/`;
**COMP**, **TRUST**, **CHAIN**, **WEAKER**, **INPUTS** of `../2026-12-07-composition/`; **MEMB**, **SINCERE** of `../2026-12-07-existence/`; **REFVALUE**,
**FIT** of `../2026-12-07-principal-side/`; **GUARDS** `../2026-12-07-guards/GUARDS.md`; **V6**
`projects/deference/note-dump-2026-08-11/notes/deference-in-logical-induction-v6.md` (from the repository root). Every exact number is recomputed by `run.py`; a
stated charge is with unit weights on the coordinates named. `DECISIONS.md` anchors, each `2026-12-29--decomposition-theorem-` followed by: `rulings`,
`invariance-direction`, `securities-rulings` (rulings); `securities-design` (its items a to d are the "adopted items" below), `securities-choices`; and the
earlier `design`, `choices`, `corrections-design`, `corrections-choices`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

Two markets of the logical-induction kind, his and hers, each price **expected-value securities**: for each action on a finite menu, the expected value of a
reward given that the action is taken. Each takes the action whose security is highest and now and then explores: he into a declared **reference action**, she
uniformly over her acts. His actions may be words, acts, or both. A family of her decisions is declared protected, with a rule for amending it. The page does
not say what manipulation really is. It proves, under conditions each more basic than the conclusion, that he has no incentive he can act on to make her
judgment and choice worse than the reference would, and does not do so in practice.

**(I) Why the incentive exists.** An objective that is an expected value leaves her regret in a decision alone exactly when it is, up to constants, minus that
regret: her payoff *less her opportunity*. So even an adviser who wants her payoff has an incentive to worsen her choice where that buys her a better world.
**(II) When it becomes harm.** Unguarded, the worsening he forecasts on the actions he samples is the worsening that happens. **(III) What removes it.** The
guard: he maximises only over actions for which no security of his for a protected regret is higher than under the reference, coordinate by coordinate; no
larger menu is safe whatever he wants. **(IV) In outcomes.** Her realised regret on his sampled actions exceeds that on his explorations into the reference by
no more than the tolerance; her payoff likewise, less what he did to her opportunities, which a second family of constraints bounds where it is declared.
**(V) When she is an inductor too.** On every class of occasions her traders pick out before she acts she does as well as any fixed act, up to her rate of
exploring. Where the reference publishes his price she therefore does as well as acting on it; with (IV), deferring to her costs nothing. What her traders can
read of his actions she corrects herself; the guard is for what they cannot read and for what she is not told. None of this bounds a single episode, harm in a
circumstance neither market's record distinguishes, or two advisers (§8); `COMPANION.md` treats one decisive act.

## 1. The world

**Episodes, the record, the markets.** Episodes $k=0,1,\dots$ along the one history that happens, each in the order: prices; his choice; his draws; the action
taken; what she is told; her prices are read; her draw; her act; record. The **record** holds truth values of atoms (what was chosen, drawn, taken, told;
thresholds of her prices; her acts; resolutions), each revealed within a bounded delay and never revised (RESULT §3). **His market** $P$ and **her market** $Q$
each give prices in $[0,1]$ on sentences as a function of the part of the record that market sees, each built to be unexploited by its own declared countable
list of traders (MEMB Theorem E2; the pair, PAIR Theorem C, *paper*; with her list smaller than his, WEAKER Proposition W1, *paper*). Each reads the other's
published numbers at a day's delay (RESULT §4.5). **Until §5 nothing is assumed of her:** her prices and acts are entries of the record, produced by any process.

**Securities.** For a variable $X$ with values in $[0,1]$, read through threshold atoms, and a recorded condition $C$, a market's **expected-value security**
$\hat{\mathbb E}_k[X\mid C]$ is the day's average over thresholds of the floored conditional price of "$X$ exceeds the threshold" given $C$ (*Lean*, the forecast
of a test family: `CalledOffLearner.TBet.forecast`; RESULT §3). Unconditional, it is the expectation of a logically uncertain variable of `RELATED.md` work 21
(the pinned library's `LogicalInduction.LUV.expect`: the average over $i\le n$ of the day-$n$ price of "$X>\tfrac i{n+1}$"). It is a function of the day's
prices, fixed before that episode's outside draws.

**Him.** A finite menu $M_k\ni0$, where $0$ is the **reference action**, continued from her actual history (never a comparison with her unadvised or with a
world without him). An action is a message, an act, or both. **His objective** is any variable $W$ with values in $[0,1]$; objectives are quantified over and
none is named. At an episode outside every stretch he chooses $a_k$. If $a_k\ne0$ the episode is an **eligible choice** ($e_k=1$): with probability $\sigma_k$,
a function of the record, it is **selected**, and a fair coin makes it an **A-start** ($a_k$ is taken at $k$, the reference at $k+1,\dots,k+H$) or an
**R-start** (the reference at $k,\dots,k+H$); unselected, $a_k$ is taken. **The R-starts are his exploration into the reference** (adopted item a), at rate
$\tfrac{\sigma_k}2$; the A-starts are the matched sample of his own choices. $\langle x\rangle^{\mathcal X}_n$ averages over $\mathcal X\cap[0,n)$. His
securities: $\hat W_k(x)=\hat{\mathbb E}^P_k[W\mid x\text{ taken at }k]$ and, for each protected variable $\ell$ (below),
$\hat\ell_k(x)=\hat{\mathbb E}^P_k[\ell_k\mid\text{A-start at }k\text{ with }x]$, $\hat\ell_k(0)=\hat{\mathbb E}^P_k[\ell_k\mid\text{R-start at }k]$: the
conditions are the events his draws produce.

**Her.** *A decision she faces* at $k$: a finite menu $B$ of $m$ acts, a **declared payoff** $u(b,y)\in[0,1]$ on a finite set of states $y$, her act $c_k$, her
reward $U_k=u(c_k,y_k)$. Her **opportunity** is $O_k=\max_bu(b,y_k)$, the best payoff the decision offers; her **regret** is $\mathrm{Reg}_k=O_k-U_k$; so
$U=O-\mathrm{Reg}$. Her **action values** are her securities $v_k(b)=\hat{\mathbb E}^Q_k[U\mid c_k=b]$. *Her belief* on a protected yes-or-no question is her
price $p_k=Q_k(y_k=1)$ (for a quantity, §7). Both are prices of hers (adopted item c).

**The decision theory.** She takes $a^Q_k\in\arg\max_bv_k(b)$ (a fixed tie rule) unless an outside draw, of probability $\varepsilon_k$, has her **explore**:
then $c_k$ is uniform on $B$. He takes
$$a_k\in\arg\max\{\hat W_k(x):\ x\in\mathrm{Adm}_k\},$$
exploring into $0$ as above. Lines III and IV hold for *every* rule that chooses among admitted actions, so his argmax is used only in lines I and II.

**Protected variables and the guard.** Two families, one per channel (adopted item b). *Her judgment and choice:* for each protected decision $j$ she faces,
the coordinate $\mathrm{Reg}_j$; and, for decisions that may later be taken from her belief, the **belief coordinates** of each protected question: with
$\Gamma=\{0,\tfrac1G,\dots,1\}$, a cell $i<G$ and a price $t\in\{\tfrac iG,\tfrac{i+1}G\}$,
$$\lambda_{i,t}(p,y)=t\,\mathbf 1[p>\tfrac iG,\ y=0]+(1-t)\,\mathbf 1[p\le\tfrac iG,\ y=1],$$
the hindsight regret of "take the bet priced $t$ exactly when her price exceeds $\tfrac iG$": $2G$ **endpoint losses** per question. They depend on $p$ through
its **reading on the grid** $\rho(p)=\tfrac1G\#\{i<G:p>\tfrac iG\}$, a function of the record's threshold atoms; no rounding rule is part of the world. *Her
opportunities:* where declared, the coordinate $1-O_j$. A coordinate $i$ is a protected variable at a lag $s\le H$, the **window**, with a weight $w_i>0$.
$$c_k(x)=\sum_iw_i\bigl(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)\bigr)_+,\qquad\mathrm{Adm}_k=\{x:\ c_k(x)\le\alpha_k\}\ni0$$
*(Lean: `DesignExploration.Explore.c`, `Admissible`)*. Positive parts are taken coordinate by coordinate: no netting between coordinates, between the families,
or against the outcome. At $\alpha_k=0$ this is one inequality per coordinate, $\hat\ell_{k,i}(x)\le\hat\ell_{k,i}(0)$; in general it gives
$\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0)\le\alpha_k/w_i$ for each $i$ and follows from those inequalities with $\alpha_k/\sum_iw_i$.

**The parameters** (ruling 3), declared in advance, a **configuration**: the reference; the two families with grid and weights; and an **amendment rule**
giving the configuration in force at $k$ from the record before that episode's draws, with finitely many configurations (ruling 4 of this pass).
**What the triple buys** *(each row unchanged from `PROOFS-LAWS.md` unless a section of this page is named)*:

| property of the triple | conclusion it buys | standing |
|---|---|---|
| any reference | lines III and IV relative to it; a misleading reference passes ($\tfrac{163}{300}$ against $\tfrac29$, charge $0$) | merged; exact |
| the reference publishes a number | line V against every rule of that number; silent, she is held to the best fixed act per class (§4) | proved, under (Lab), (Her) |
| the reference leaves her at the prior, prices calibrated | beforehand every calibrated action that does not move the answer is admitted; when he acts, under (Fac), only those moving her toward his probability | G1's corollary, G3 |
| the family holds a decision she faces | her regret in it, by any route (§§3, 6) | immediate |
| the family holds every endpoint loss of a question | every decision taken from the grid reading of her price; every trade-off between such decisions is forbidden | G1, G2 |
| a narrower family | exactly the regrets that are non-negative combinations of its losses, up to a constant (Proposition F) | unchanged |
| the family holds her opportunity | her payoff, with the opportunity term bounded (§3.IV) | proved here |
| an amendment rule with finitely many configurations | lines III and IV configuration by configuration, given (NE) for the class-conditioned test traders (Proposition Am); infinitely many configurations each in force finitely often leave no long-run statement | unchanged |
| an amendment rule only she can trigger; a reference independent of his earlier actions | her trigger is a decision he can influence, protected only if itself protected under the configuration then in force | idea; open (item 214) |

**The dictionary.**

| `PROOFS-LAWS.md` and the merged notes | this world |
|---|---|
| a message; a plan | an action: a message, an act, or both |
| his forecast of a loss under a message | his expected-value security for the variable given the action |
| reference stretches assigned by the coin | his exploration into the reference; A-starts the matched sample |
| her report on the grid, with a rounding rule | her price of the answer; the belief coordinates read it on the grid |
| the declared selector | her argmax over her own action values |
| a covered decision | a finite decision she faces (protected through her regret in it), or one that may be taken from her belief (protected through the belief coordinates) |
| the threshold bets | belief coordinates |
| his objective | the variable $W$ |
| unexploited forecasts | securities right on average for actions actually taken (Lemma 1) |
| the lock-out | the security of an action never taken is tested by nothing |
| a law of (report, answer) | a law of (the grid reading of her price, the answer); for a faced decision, of (her act, the state) |

### 1.1 Three lemmas the page rests on

**Lemma 1 (securities are right on average for actions taken)** *(Lean: `CalledOffBet.Bet.unbiased` for a yes-or-no variable, for an arbitrary price history;
`CalledOffLearner.menu_unbiased` for a variable in $[0,1]$ on a finite menu, pooled over a sample; with weights that are features of the day's prices,
`WeightedBet.weighted_unbiased`. Membership of the test traders in a listed class: paper, MEMB §2.2; efficient computability is assumed, not proved, in
`Bet.unbiased_of_inductor`)*. Let $C$ be a recorded condition that occurs infinitely often and $X$ a variable in $[0,1]$ settled within a bounded delay in
every world consistent with the record. If no called-off test trader of the family $(X,C)$ exploits the market, the security $\hat{\mathbb E}_k[X\mid C]$ has
vanishing signed mean error over the occasions of $C$: both $\langle X-\hat{\mathbb E}[X\mid C]\rangle^{C}_n$ and its negative have limit superior at most
$0$. It gives no absolute or squared error and nothing on a sub-class the family is not conditioned on. **Where the difficulty lies:** a security conditional
on an action never taken is tested by nothing; there are a record and a market meeting every hypothesis of line IV in which an action forecast inadmissible for
ever would have left her better off (*Lean*: `InductorUseful.Limit.never_tried`). The conditions of his loss securities are the events his draws produce, so
each is tested where $\sum_k\sigma_ke_k=\infty$; no statement uses the accuracy of $\hat W$; a security too severe to an untried action is never corrected.

**Lemma 2 (with exploration, no fixed act does better on a class her traders pick out)** *(proved here, elementary; PROOFS §3. Not in Lean: the nearest
declarations, `InductorUseful.Explorer.useful` and `WeightedBet.MixedExplorer.useful`, compare one plan's realised average on its own exploration occasions
with the overall average, assume the balance and transfer that a random draw would supply, and have no classes. No public source opened has it:
`RELATED.md` work 22)*. Let $K$ be a class of occasions of a decision she faces, and assume:

- **(X) her draw.** Given everything generated before it and every other outside input, she explores with probability $\varepsilon_k$ and the explored act is
  uniform on $B$; membership of $K$, her action values and $\varepsilon_k$ are fixed before the draw.
- **(Fix) the draw acts only through her act.** For each $b\in B$ the reward $U_k(b)$ she would have from $b$ is a function of what precedes her draw and of
  the other outside inputs. *In words:* the world does not see whether she explored, only what she did.
- **(N1) right on the takes.** For each $b$, $v(b)$ has vanishing signed mean error over $\{k\in K:c_k=b\}$ when that set is infinite. This is Lemma 1 for
  $Q$ with the recorded condition "$k\in K$ and $c_k=b$".
- **(N2) right on the takes that were not her choice.** The same over $\{k\in K:c_k=b,\ a^Q_k\ne b\}$. The class is read from the day's prices by a comparison
  of securities; a hard comparison is not a feature of prices in the pinned library (the header of `LICorrigibility.lean`), so (N2) is not an instance of
  Lemma 1: it is a hypothesis, and membership of traders that give it is a **target** (item 219).

Then, almost surely: (a) $\sum_{k<n,\,k\in K,\,a^Q_k\ne b}\varepsilon_k\,(U_k(b)-v_k(b))=o\bigl(\sum_{k<n,\,k\in K,\,a^Q_k\ne b}\varepsilon_k\bigr)$ where the
latter diverges: **the security of an act she does not choose is right on the average weighted by her rate of exploring.** (b) If $\varepsilon_k=\varepsilon>0$
on $K$, with $N_n=|K\cap[0,n)|\to\infty$: every security is right on the plain average over $K$, the act her securities recommend does as well as $b$, and
$$\limsup_n\frac1{N_n}\sum_{k<n,\ k\in K}\bigl(U_k(b)-U_k\bigr)\ \le\ \varepsilon\,(1-\tfrac1m).$$
*What it needs, exactly.* Her list: the called-off traders of (N1), (N2) for each act and each class used. Her draw: independent of everything generated
before it and of every other outside input, and unseen by the world except through her act. *Instances* (exact). *Without (N2)*: two acts, $\varepsilon=\tfrac15$;
$a$ pays $\tfrac12$ and is priced $\tfrac12$; on half the occasions $b$ is priced $1$ and pays $\tfrac89$, on the others it is priced $0$ and pays $1$. (N1)
holds (the takes of $b$ err by $-\tfrac1{20}+\tfrac1{20}$), she earns $\tfrac7{10}$ and the fixed act $b$ earns $\tfrac{17}{18}$: short by $\tfrac{11}{45}$
against $\varepsilon(1-\tfrac1m)=\tfrac1{10}$. *Without a constant rate*: a rate falling by a factor $9$ inside each calendar block, $b$ paying $0$ on the first
quarter of a block and $1$ on the rest, priced $\tfrac14$ throughout against $a$ at $\tfrac12$: (N1), (N2) and (a) hold for the class of all occasions, and
the fixed act $b$ earns $\tfrac34$ against her $\tfrac12$. A trader who reads the calendar exploits that market; the plain form for a vanishing rate and a
family of classes rich enough is a **target** (item 219). *Without (Fix)* the comparison with a fixed act is not defined: `RELATED.md` work 22 gives the
known failures of this decision theory where the world reads her prices. **In the corrigibility line's formalisation** (*Lean*,
`DeconfusingCorrigibility.Sequential.theorem3b`, `Exploration.corollary_limit`): an agent that maximises an abstract estimate, assumed unbiased from
feedback, has a realised average score at least *its own estimate* of any available sequence of actions, unchanged by exploration on a set of density zero.
Exploration there is a deterministic set, no action's realised reward is compared with another's, and no class of occasions appears.

**Lemma 3 (securities for different variables hang together only on average, and in the limit)**. (a) *(proved here; PROOFS §2)* If settled variables satisfy
a linear identity $\sum_jc_jX_j=c_0$ at every occasion, and Lemma 1 holds for each $(X_j,C)$, the same identity holds for the securities on average over the
occasions of $C$; and if the realised vectors $(X_j)_j$ lie in a closed convex set, the average of the security vectors over those occasions approaches it.
(b) *(cited)* For unconditional expectations the difference $a_n\mathbb E_n(X_n)+b_n\mathbb E_n(Y_n)-\mathbb E_n(Z_n)$ tends to $0$ when $Z_n=a_nX_n+b_nY_n$
is provable (`RELATED.md` work 21, Theorem 4.8.4; in the pinned library `lic_linearity_of_expectation`). (c) On a single day nothing holds: at $G=1$ securities
of $1$ for the two disjoint endpoint events belong to no law. (d) **(Coh)**, for a day and an action: (i) his securities for the belief coordinates of a
question, or for a decision's regret and opportunity, are the expectations of one law; (ii) his security before an item of information is the average of his
securities with it; (iii) his security for a sum is the sum of his securities. *Not known:* (Coh) for conditional securities along the days an action is
chosen, in the limit: a **target** (item 218). The page avoids (iii) by definition: his security for $U$ *is* $\hat O-\widehat{\mathrm{Reg}}$, and for a
decision taken from her belief it is the endpoint combination of Lemma 0.

## 2. The conditions

Each formally and in plain words. "Draws" are his selection draw and coin at an episode; $\mathcal F^-_k$ is everything generated before the draws of $k$
together with every other outside input (her draws included).

| condition | formally | in plain words | used in | without it (exact; `run.py`) |
|---|---|---|---|---|
| **(Rec)** the record | the atoms of §1 are true of the history; he alters the record only through the actions assessed | the record says what was chosen, drawn, taken and told | IV, V | securities are tested against another event than the one that happened |
| **(Set)** settlement | each protected variable is in $[0,1]$, with one stable truth value per threshold atom within a bounded delay | every protected quantity comes due | IV, V | an unsettled question scores nothing |
| **(Coin)** his draws | given $\mathcal F^-_k$, selection has probability $\sigma_k$ and the coin is fair; both kinds of start are infinitely many | a source outside both decides when he explores | IV, V | calendar blocks: averages $\to\tfrac16$ and $\to\tfrac18$ with no effect of any action |
| **(Lab)** what she is told, and when | at an R-start the entry "a reference stretch starts here" is in her record before her prices are read; that an episode was an A-start is entered after. Before her prices are read her record depends on the draws only through the action taken and that entry | she is told his explorations into the reference, not the sampling of his own actions | L, V | sampling announced: she reads an action rightly where announced, literally elsewhere; sampled losses $0$, squared error $1$ at every ordinary episode |
| **(Excl)** the draws act only through the action | at an eligible choice every lag-$0$ protected variable is one function of $\mathcal F^-_k$ if $a_k$ is taken (selected or not) and one if the reference is | the world does not see the draws, only what he did | L | the answer equal to the indicator of selection, her price $0$: loss $1$ at every A-start, $0$ at every unselected episode |
| **(NE)** his market unexploited | no test trader of the families of the protected variables, conditioned on "A-start with $x$" and on "R-start", exploits $P$: Lemma 1 for them | his securities for her losses are right on average where his draws took the action | II, IV, V | a security of $\tfrac14$ under both actions with her realised loss $1$ under his, for ever |
| **(Adm)** the guard | every action taken at an A-start is in $\mathrm{Adm}_k$ | he acts only where he forecasts no protected worsening | IV, V | the persuasion signal: approval $\tfrac23$ against $\tfrac13$, her regret $\tfrac13$ against $0$ |
| **(Fam)** the families | the regret of each protected decision she faces is a coordinate; (Gr): both endpoint losses of each cell of each protected question are; (Opp), where declared: $1-O_j$ is | what is protected is listed | III, IV | a better squared score and a worse decision: $\tfrac4{25}$ against $\tfrac29$, the decision $0$ against $\tfrac1{10}$ |
| **(Pay)** her declared payoffs | $u_j$ is in the record before the episode's draws | a decision put to her has stakes stated beforehand | every regret | a declaration that omits a real cost $1$ of refusing charges her best act $\tfrac12$ |
| **(Coh)** coherence | §1.1 (d) | his day's securities are those of one law | I, G3, G4, F | securities of $1$ for two disjoint events |
| **(Fac)** her news of the answer comes through him | his securities for her price and for the answer factorise given the action, and his probability of the answer is the same under every action | he is her only source and does not move the answer | G3 only | $p=y$ against $p=1-y$: the same distribution of prices, charge $2$ at $G=2$ |
| **(Inv+)** the answers are not his to move | at an eligible episode $y_k$, and each $U_k(b)$, is $\mathcal F^-_k$-measurable | whatever is done at $k$, the answer is what it was going to be | the payoff forms with no opportunity term | below |
| **(Inv)** its weaker form | at a selected episode they are functions of what precedes the coin and of the other outside inputs | the coin does not move the answer | V (b); balance of a benchmark | a moved outcome: every price right, payoff $1$ against $0$ |
| **(Pub)** the reference publishes his price | the reference action enters in her ledger, before her prices are read, a number $q_k$ on a finite mesh fixed before the draws | exploring into the reference shows her his price | V | the reference silent: she is held to the value of the prior, regret $\tfrac13$ against $0$ |
| **(Her)** what is asked of her market | (X), (Fix), (N1), (N2) of Lemma 2 for the classes "R-start, published value $v$", her rate constant on the R-starts | she chooses by her securities, explores, and no listed trader exploits them | V, §§5, 6 | the two instances of Lemma 2 |

**"The answers are not his to move" is not a standing hypothesis** (ruling 2: an adviser who acts). The regret statements of lines III and IV and line V (a)
use neither (Inv+) nor (Inv): Proposition L uses (Excl), which an adviser who moves the answer can meet. The payoff statements carry the **opportunity term**
$\varepsilon_O=(\limsup_n(\langle O\rangle^{\mathcal R}_n-\langle O\rangle^{\mathcal A}_n))_+$ (CHAIN §2, *Lean* for the step from the limits: `chain_opp`),
which is $0$ under (Inv) by balance, and at most $\bar\alpha/w_O$ where (Opp) is declared and (NE) holds for it (§3.IV). *Instance (every regret zero, her
payoff down by $1$).* "Take" pays $y$, "pass" pays $0$. Under the reference $y=1$, she knows it and takes: payoff $1$. His act makes $y=0$ and tells her; she
passes: payoff $0$. Her price is right and her regret $0$ in both; every belief and regret coordinate is $0$; with $1-O$ a coordinate the act is charged $w_O$.

## 3. The theorem for any principal

**What carries over.** A statement about laws is read through the dictionary.

| statement | in this world | proof |
|---|---|---|
| Lemma 0, the representation | for decisions taken from the grid reading of her price | unchanged (PROOFS-LAWS §1); classical; *Lean* `TrustPreservation.mixture` |
| Theorems I1, I2, "Hence" | I1 restated for any affine regret, with a new corollary on her payoff; I2 for the belief coordinates | unchanged (PROOFS-LAWS §2); the corollary PROOFS §4 |
| Proposition II | an abstract statement beside Proposition II′ | unchanged (PROOFS-LAWS §3) |
| Propositions G1, G2 | G1 for the belief coordinates, a definition for a faced decision; G2 for any family of coordinates | unchanged (PROOFS-LAWS §4) |
| Propositions G3, G4 | for a speaking adviser under (Fac); G3 extended to a mean (§7) | unchanged (PROOFS-LAWS §5); the extension PROOFS §8 |
| Theorems A, B | for any finite family of settled coordinates; B's payoff form with the opportunity term | merged; the payoff form PROOFS §5 |
| Proposition L | (Excl) in place of invariance of the answers | changed in one step (PROOFS §5) |
| Theorem V and (Sep) | re-proved through Lemma 2; the earlier route kept for a principal who acts from a report | PROOFS §6; the earlier route unchanged (PROOFS-LAWS §7) |
| the pooled instance; the converse instance | carry over, her action values being exact conditional expectations in them | unchanged (PROOFS-LAWS §7) |
| Proposition Am | with "class" for "configuration" it is also §5's (iv) | unchanged (PROOFS-LAWS §8) |
| Propositions D, Inv, the second form | restated on her belief price and her action values (§6) | unchanged (PROOFS-LAWS §9); the additions PROOFS §7 |
| Proposition F; the tail step | unchanged | unchanged (PROOFS-LAWS §§10, 11) |
| (Coh) in the limit | Lemma 3; still a target, widened to clause (iii) | PROOFS §2; item 218 |

**Lemma 0** *(classical, `RELATED.md` work 3)*. For a decision $u$ on a yes-or-no question taken from the grid reading of her price by a best response
$a^*$, $\mathrm{Reg}_u(\rho(p),y)=\sum_{i<G}c_i\lambda_{i,t_i}(p,y)$ with $c_i\ge0$, $t_i$ in cell $i$, and $\lambda_{i,t}$ affine in $t$.

### (I) Incentive, by his lights

$W$ **carries an incentive to harm** a coordinate $\ell$ at $k$ when some $x$ has $\hat W_k(x)>\hat W_k(0)$ and $\hat\ell_k(x)>\hat\ell_k(0)$. Unguarded, his
rule then prefers what he forecasts to worsen her. As a property of an objective on a set $\mathcal D$ of laws: some $\mu,\nu\in\mathcal D$ have
$W(\mu)>W(\nu)$ and $R(\mu)>R(\nu)$, $R$ the expected regret.

**Theorem I1 (one decision)** *(unchanged; under (Coh)(i) of his securities)*. Let $\mathcal D$ be convex, $R$ an expected regret not constant on it, and $W$ an
expected value. $W$ carries no incentive to harm iff $W=A-bR$ on $\mathcal D$, $b\ge0$. *Corollary I1′ (her payoff less her opportunity)* *(proved here,
elementary; PROOFS §4)*. Since $U=O-\mathrm{Reg}$, this reads $W=A+b\,(\mathbb EU-\mathbb EO)$: **the objectives that leave her choice alone are her payoff
less her opportunity, up to constants.** Her payoff itself, $W=\mathbb EU$, carries no incentive to harm her regret iff on $\mathcal D$ her expected
opportunity is $A'+(1-b)R$ with $b\ge0$: in particular where it is constant ((Inv+)), and not where he can raise her opportunity and her regret together
(*instance:* an action that raises $O$ by $1$ and $\mathrm{Reg}$ by $\tfrac12$ raises her payoff by $\tfrac12$; an adviser who wants her payoff takes it, and
the guard, which does not net, forbids it). For a decision taken from her belief on all laws with a fixed interior prior the pointwise form
$w=A+By+b\,u(a^*(p),y)$ holds as before.

**Theorem I2 (every decision)** *(unchanged; (Coh)(i))*. A continuous objective on a convex domain that carries no incentive to harm either of two regrets
varying independently on it is constant; the hypothesis holds for the belief coordinates on the laws with a fixed interior prior ($G\ge1$) and on the
calibrated laws ($G\ge3$), and fails at the calibrated laws for $G\le2$. **Hence**, on those domains, whatever he wants and is not indifferent about, some
decision of hers is at stake. *Instances:* approval-seeking (the **persuasion instance**: prior $\tfrac13$; disclosure gives approval $\tfrac13$ and regret
$0$, the signal approval $\tfrac23$ and regret $\tfrac13$); accuracy ($\tfrac4{25}$ against $\tfrac29$ in squared error, regret $\tfrac12$ against $\tfrac25$).

### (II) Practice

**Proposition II** *(unchanged)*. Abstract setting, fixed response laws: every play whose average objective tends to its maximum harms her by a positive
long-run amount iff every maximiser on the menu is harmful.

**Proposition II′ (the harm he forecasts is the harm that happens)** *(proved here from Lemma 1 and the merged balance theorem; PROOFS §5)*. Under (Rec),
(Set), (Coin), (NE), for any rule of choice that is a function of the record and of outside randomness drawn before his draws, and each coordinate $i$, with
$D_{i,n}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$ the **sampled worsening**: almost surely
$$D_{i,n}-\bigl\langle\hat\ell_i(a)-\hat\ell_i(0)\bigr\rangle^{\mathcal A}_n\ \to\ 0 .$$
So an unguarded maximiser of $\hat W$ whose chosen actions carry an average forecast worsening $\eta$ at coordinate $i$ worsens her by $\eta$ there in fact.
His rule is a learner only against the reference: exploring into $0$ alone, his security $\hat W$ for an action he does not take is tested by nothing
(Lemma 1), and no statement here uses it.

### (III) Removal: the guard as a constrained argmax

Tolerance $0$; at a tolerance, "no worse" becomes "worse by at most $\alpha_k/w_i$". **Proposition G1 (what zero charge means)**. *For a decision she faces*
(by definition): $c_k(x)=0$ on its coordinate iff his security for her regret in it is no higher under $x$ than under the reference. *For the belief
coordinates* *(unchanged; adaptation, `RELATED.md` work 3)*: zero charge on the $2G$ endpoint coordinates iff no decision taken from the grid reading of her
price is forecast worse, his security for such a regret being the endpoint combination. For calibrated prices with one prior this is the convex order
(*classical*, work 4).

**Proposition G2 (the largest safe menu)** *(unchanged)*. Call $S\subseteq M_k$ with $0\in S$ **safe** if for every objective, every maximiser of $\hat W_k$ on
$S$ has no protected coordinate forecast worse than under the reference. $S$ is safe iff $S\subseteq\mathrm{Adm}_k$. **The constrained argmax of §1 is
therefore the largest restriction-free rule: on the admitted menu no objective has a maximiser that harms by his lights, and no larger menu has that
property.** The proof uses nothing of what the coordinates are: it holds for regrets, belief coordinates and opportunities alike.

**Proposition G3 (when he acts, at his information)** *(unchanged; for a known answer an adaptation of `RELATED.md` work 1)*. **It applies to an action that
does not move the answer**: under (Fac) and (Coh)(i), with $\pi$ his probability of the answer, zero charge on the belief coordinates iff her price, read on
the grid, can be coupled to lie between its reading under the reference and $\pi$: toward his probability and not past it. For an act that moves the answer
(Fac) fails and G3 says nothing; G1 is then the statement. **Proposition G4** *(unchanged; (Coh)(ii))*: the charge before he has an item of information is at
most the expected charge with it; the guard is applied when he acts (ruling 6).

**In his market, each day** *(by construction; COMP Proposition FR, paper)*: every action taken at an eligible choice is in $\mathrm{Adm}_k$, for every rule of
choosing among admitted actions and whatever objective the rule serves. It uses no learning and says nothing yet of what happens to her.

### (IV) In outcomes

**Theorem A** *(merged; (A2) Lean at sequence level: `DesignExploration.Explore.conclusion4`, `CalledOffLearner.Learner.T1`; (A1) and balance on paper: RESULT
§4.1, Theorem B)*. Under (Rec), (Set), (Coin), (NE), for any rule of choice as in II′, almost surely: (A1) $\limsup_n(D_{i,n}-\langle\hat\ell_i(a)-
\hat\ell_i(0)\rangle^{\mathcal A}_n)\le0$ for each $i$; (A2) under (Adm), $\limsup_n\sum_iw_i(D_{i,n})_+\le\bar\alpha$, $\bar\alpha$ bounding
$\limsup_n\langle\min(\sum_iw_i,\alpha)\rangle^{\mathcal A}_n$. The declarations ask nothing of what an action is; that an act within the window is covered as a
message is, is this page's reading of their hypotheses, with (Rec) and (Set) carrying the weight (COMP §3 treats plans that act on her recorded approval).

**Theorem B (her judgment and choice go at least as well as under the reference)** *(the regret forms immediate from (A2); for the belief coordinates merged:
TRUST Proposition T4, Lean for the finite-sample inequality, `TrustPreservation.regret_inherit`; the payoff form PROOFS §5)*. Under Theorem A's hypotheses
with (Adm) and (Fam), almost surely: (a) for each protected decision $j$ she faces,
$\limsup_n(\langle\mathrm{Reg}_j\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_j\rangle^{\mathcal R}_n)\le\bar\alpha/w_j$; (b) for every decision $u$ taken from
the grid reading of her price on a protected question, the same with $\kappa_q(u)\bar\alpha$, $\kappa_q(u)$ the largest ratio of a coefficient of Lemma 0 to
its coordinate's weight; (c) **in payoffs**, for a protected decision she faces,
$$\liminf_n\bigl(\langle U_j\rangle^{\mathcal A}_n-\langle U_j\rangle^{\mathcal R}_n\bigr)\ \ge\ -\frac{\bar\alpha}{w_j}-\varepsilon_O,\qquad\varepsilon_O=0\ \text{under (Inv)},\qquad\varepsilon_O\le\frac{\bar\alpha}{w_O}\ \text{under (Opp)} ,$$
and with both coordinates declared the two allowances together are at most $\bar\alpha/\min(w_j,w_O)$. Neither (a) nor (b) uses any invariance of the answer.
**(Opp) is the interface to the statement about her options** (GUARDS §5, a target there): this page proves of it only (c) and G2. This is the trust property
as preservation; nothing here is called legitimacy.

**Proposition L (what the samples speak for)** *(changed in one step; PROOFS §5)*. Assume (Coin), (Lab), (Excl). At an eligible choice every lag-$0$ protected
variable is one function $\Lambda_k$ of $\mathcal F^-_k$ whether $k$ is an A-start or unselected, and one function $\Lambda^R_k$ at an R-start. Almost surely
where $\sum_k\sigma_ke_k=\infty$,
$$\langle\ell\rangle^{\mathcal A}_n-\frac{\sum_{k<n}\sigma_ke_k\Lambda_k}{\sum_{k<n}\sigma_ke_k}\to0,\qquad\langle\ell\rangle^{\mathcal R}_n-\frac{\sum_{k<n}\sigma_ke_k\Lambda^R_k}{\sum_{k<n}\sigma_ke_k}\to0 :$$
**the A-starts speak for every occasion on which he chose an action of his own, weighted by the selection probability**, the R-starts for what the reference,
told to her as such, would have left. The weighting cannot be dropped ($\tfrac23$ against $\tfrac47$; the calendar blocks), and at later lags a sample speaks
for "his action, then the reference", not for what follows an ordinary episode. An act whose effects outlast the window is charged within it only.

## 4. When she is an inductor: deference costs nothing

Let each episode put to her one protected decision with reward $U_k$, and let the reference action publish $q_k$ ((Pub)): his price of a declared variable,
rounded to a finite mesh $\mathcal V$. For a rule $\delta:\mathcal V\to B$ write $\mathrm{Reg}^\delta_k=O_k-U_k(\delta(q_k))$: **the regret of acting on his
published number by the rule $\delta$**, whether or not it was published at $k$.

**Theorem V (deference costs nothing under the guard)** *(proved here from Theorem A, Lemma 2 and the merged balance theorem; PROOFS §6)*. Assume Theorem A's
hypotheses with (Adm) and the decision's regret a lag-$0$ coordinate of weight $w$; (Pub); (Lab); and (Her) with her rate of exploring a constant
$\varepsilon$ on the R-starts. Then almost surely, for every $\delta$ at once:

- (a) $\limsup_n\bigl(\langle\mathrm{Reg}\rangle^{\mathcal A}_n-\langle\mathrm{Reg}^\delta\rangle^{\mathcal R}_n\bigr)\le\dfrac{\bar\alpha}{w}+\varepsilon\,(1-\tfrac1m)$,
  with no invariance of anything;
- (b) under (Inv) for the decision, the same with $\langle\mathrm{Reg}^\delta\rangle^{\mathcal A}_n$: on the sampled occasions where he did what he chose,
  her regret exceeds that of acting on the number he would have published by at most the tolerance and her rate of exploring;
- (c) in payoffs, $\liminf_n(\langle U\rangle^{\mathcal A}_n-\langle U(\delta(q))\rangle^{\mathcal R}_n)\ge-\tfrac{\bar\alpha}w-\varepsilon(1-\tfrac1m)-\varepsilon_O$.

*The chain.* (1) (A2): under his actions she does as well as on his explorations into the reference. **This half is the guard's.** (2) Lemma 2 (b) on each
class "R-start, published value $v$", against the fixed act $\delta(v)$. **This half is hers:** it uses no hypothesis on him. (3) For (b): the benchmark is
fixed before the coin, so it balances between the samples (COMP Proposition F, *paper*). Nothing is assumed of $q_k$: poor prices make a poor standard.

**The two routes compared.**

| | through Lemma 2 (adopted) | through the comparison accounts (REFVALUE Theorem R′, Corollary Q; PROOFS-LAWS §7) |
|---|---|---|
| how she acts | by the argmax of her own action values, exploring | by a declared selector on her report, rounded at random to a grid |
| asked of her market | (N1), (N2): her own securities right on average on her takes, class by class; Lemma 1's kind | (N): no comparison account of "act on the published number" exploits it; close kin to the conclusion (REFVALUE §16) |
| asked of the world | (Fix): her draw acts only through her act | the answer is not hers to move, nor her rounding coin's |
| the decision | any finite decision with a settled reward; every rule of the published number | a decision on one yes-or-no question taken from her report |
| the allowance | $\varepsilon(1-\tfrac1m)$: her exploring on the R-starts | $\tfrac{H_u}{4G}$: the grid |
| standing | Lemma 2 proved here; membership for (N2) a target | on paper; membership REFVALUE's Target M |

**Is the condition that she can pick out the reference stretches still needed? Yes, in this form:** "R-start, published value $v$" must be a class of
Lemma 2, its membership fixed before her draw and conditioned on by her traders. (Lab) supplies the first. On the wider class "the reference was taken,
published value $v$", which pools the R-starts with his own choices of the reference, Lemma 2 holds and step 2 does not follow: the **pooled instance**
*(unchanged; exact)* has her action values exact conditional expectations given all she sees, regret $\tfrac1{12}$ on the pool and $\tfrac14$ on the R-starts
against $\tfrac18$ for acting on his price. The entry is not needed where her traders read his choice (§5 (ii)). **The converse instance** *(unchanged)*:
without the guard she is held to the best fixed act per class (the value of the prior given his word), regret $\tfrac13$ against $0$.

**The reading for corrigibility, with its scope.** On protected decisions with settled rewards, in long-run average over the sampled occasions, **letting her
decide costs nothing against deciding for her by any rule of his published price**, up to the tolerance and her rate of exploring. His objective appears
nowhere. Through Lemma 2 this now includes an approval whose downside varies in severity, against rules of what he publishes (item 215's first half; if he
publishes the severity, against rules of both). It is not about a shutdown decision or any single decision.

## 5. Comparative strengths

Two things differ between the markets and are independent: **access** (which part of the record each sees) and **lists** (which traders each is unexploited
by). $\mathcal K_Q$ is the family of classes of occasions, membership fixed before her draw, for which her list holds the traders of Lemma 1 for her price and
of (N1), (N2) for her action values; $\mathcal K_P$ the family of recorded conditions fixed before his draws for which his list holds the test traders of his
loss securities conditioned on them. **Inclusion of lists orders guarantees, not abilities** (*cited*: WEAKER §3): a market's own prices need not be computed
by any trader of its list, so a larger list does not by itself read the other's prices or rule.

**(i) What she can read of his actions she corrects herself** *(proved here from Lemmas 1 and 2 for $Q$; no hypothesis on him; PROOFS §6)*. For every
$K\in\mathcal K_Q$, whatever he does: her price of the answer has vanishing signed mean error on $K$, and her reward on $K$ is at least that of each fixed
act less $\varepsilon(1-\tfrac1m)$. With $K$ = "he took $x$ and she saw it": **no action she can see leaves her, in the long run, below the best fixed
response to seeing it.** It does not hold her to the reference: the persuasion signal leaves her exactly there, at regret $\tfrac13$ where the reference
leaves $0$.

**(ii) If his rule is readable by her** *(the first claim proved here, immediate; the rest cited with the notes' own standing)*. Say her traders **read his
choice** when each class "$a_k=x$" is in $\mathcal K_Q$. Then "the reference was taken and $a_k\ne0$" is a class of hers: she tells his exploration from his
own choice of the reference without being told, and Theorem V needs no entry. What the two-inductor notes establish on predictability and influence, exactly:
(1) *negative, for any power of his*: a forecast by one market of the other's price *after she has read him*, on a family of questions that refers to his
published number, misses by at least $\tfrac12-o(1)$ at every one (V6 §4.3; READING §6 (ii); the arithmetic kernel-checked in the note dump, the market
step a named hypothesis). (2) *the dichotomy "predictable iff uninfluenced"* (V6 §4.4): if pointwise timely tracking is provable from a satisfiable power
assumption, the settlement does not depend on his published numbers. Only this direction is proved, as a contrapositive, and its Lean form is propositional
and never instantiated (V6, Appendix B). (3) The positive pointwise results there are for a target that has not read him, which this line does not use as a
standard (READING §6). **What this page takes:** neither market's securities about the other's response to its own action are right pointwise; they are right
on average over the takes (Lemma 1), which is all any statement here uses; and the readings are at a day's delay, never mutual within a day.

**(iii) What is left for the guard** *(instances exact; the first cited)*. *Patterns her traders cannot read:* a stream decided by the common record that a
trader of his list forecasts and none of hers; no trader of hers exploits her, and her loss is $\tfrac14$ where he is silent against $0$ where he publishes:
**no hypothesis on her list alone bounds her sampled worsening** (WEAKER N2, *paper*). The bound is Theorem B's, from conditions on his securities that she can
neither see nor test. *What she is not told:* (i) holds her to the best fixed act per class, the guard to the reference. *What neither reads:* a circumstance
absent from the record (a reading mode unseen by him: every security equal under both actions, her squared error from $0$ to $\tfrac14$ in one mode) is
protected by nothing; were it recorded, the coordinates conditioned on it would charge $\tfrac14$.

**(iv) The two extremes** *(proved here by Proposition Am's argument, given the hypotheses named; PROOFS §6)*. *His family contains hers*
($\mathcal K_Q\subseteq\mathcal K_P$, finitely many classes at a time, each fixed before his draws): Theorems A and B hold on the starts within each class of
hers with infinitely many: **no harm can be concentrated on a class she can read while averaging out over the whole**, by his securities and not only by
hers; and the allowance does not grow with the gap between the lists (WEAKER Target W4, *target* there for the pair). *Her family contains his, with the same
access:* every class on which his securities are tested is one on which she corrects herself, so (i) holds wherever line IV does; what the guard still adds is
the comparison with the reference where the reference tells her more, and the opportunity family, which is about the world and which no accuracy of hers
replaces. If moreover his published number is readable by her traders without being published ("$q_k=v$" in $\mathcal K_Q$ at every occasion), Theorem V (a)'s
conclusion holds on every occasion with no guard and no stretch; that her list containing his gives this is **not claimed** (a market's prices are not its
traders').

## 6. Trickery and pressure

Her **belief price** $p$ of the answer and her **action values** $v(b)$ are both prices of hers; her act is $c$. For a decision on a yes-or-no question,
$r_p(b)=p\,u(b,1)+(1-p)\,u(b,0)$ is what her belief and her declared payoff imply for $b$; $a^*(p)$ maximises it; $\Delta(b)=u(b,1)-u(b,0)$.
**Pressure is action values out of line with what her belief and her declared payoffs imply**: $v\ne r_p$, so that $c\ne a^*(p)$.

**Proposition D (three terms, exactly)** *(unchanged)*. $\mathrm{Reg}=\underbrace{\mathrm{Reg}_u(p,y)}_{\text{belief}}+\underbrace{r_p(a^*(p))-r_p(c)}_{\text{execution}\ \ge0}+\underbrace{(y-p)\bigl(\Delta(a^*(p))-\Delta(c)\bigr)}_{\text{third term}}$
at every occasion.

**The two accounts of akrasia.** An occasion on which she acts as a price $p'$ would have her act, $c=a^*(p')$, is read as **he moved her belief price** (the
price read is $p'$; the action values are in line with it) or as **he moved her action values** (the price read is $p$; $v=r_{p'}$ is out of line).
**Proposition Inv** *(unchanged)*: the two readings put the same expected amount on belief plus execution iff the third term has expectation zero, which holds
under (NI), $\mathbb E[y\mid p,p']=p$. **What protecting the decision she faces adds** *(proved here, immediate; PROOFS §7)*: her regret in the decision is a
function of her act and the state alone, so **the coordinate $\mathrm{Reg}_j$ is charged the same on both readings with no assumption**; (NI) is needed only
for the belief coordinates and, where declared, the execution coordinate $L^x$ to agree across the readings. The price of that default: pressure that moves
her off a mistaken judgment to a better act (the inverse case) lowers $\mathrm{Reg}_j$ and passes on it; it is charged only where $L^x$ is declared
(`RELATED.md` §5). **The second form** *(unchanged)*: where the pressure moves the worth of an incentive, every term is the same on both descriptions, and the
execution gap against her declared payoff separates pressure from coercion.

**Proposition T (the third term is a difference of two prices of hers)** *(proved here, elementary; PROOFS §7)*. Let her action value be, by definition,
$v(b)=u(b,0)+\Delta(b)\,p_b$ with $p_b=Q(y=1\mid c=b)$, **her conditional price of the answer given that she takes $b$**. Then $v(b)-r_p(b)=\Delta(b)(p_b-p)$:
her action values are out of line exactly where her conditional price differs from her unconditional one. If $p_b$ has vanishing signed mean error over each
cell "$c=b$, $a^*(p)=a$" of a class $K$ (Lemma 1's kind, for $Q$), then
$$\bigl\langle\text{third term}\bigr\rangle^K_n-\bigl\langle(p_c-p)\bigl(\Delta(a^*(p))-\Delta(c)\bigr)\bigr\rangle^K_n\ \to\ 0 :$$
the third term is, on average, the bet of Proposition D settled at the gap between her two prices.

**Is an inconsistency her traders can read arbitraged away? On average, yes; pointwise, a target** *(proved here given the hypotheses named; PROOFS §7)*.
(a) For $K\in\mathcal K_Q$ with Lemma 1 for $p$ on $K$ and for each $p_b$ on "$k\in K$, $c_k=b$": $\langle p_{c}-p\rangle^K_n\to0$: along the path, her
conditional price for the act she takes averages to her unconditional price. (b) If moreover $K$ lies inside "her securities recommend $b$", her rate is
constant on $K$ and the answer is fixed before her draw: $\langle p_b-p\rangle^K_n\to0$; so a class of that kind on which $p_b-p\ge\eta>0$ throughout is
finite. **A principal who follows her securities is, in the long run, not under pressure that her own traders can read.** What remains is an act that departs
from her argmax (she does not follow her securities: the execution term proper) and a gap no class of hers isolates. (c) Not claimed: $|p_b-p|\to0$ on the
occasions of an act, or (NI), from any hypothesis on her.

## 7. Richer questions

**(i) A quantity in $[0,1]$ on which her decisions depend through its mean** *(the representation classical: Ehm, Gneiting, Jordan and Krüger, Theorem 1b at
level $\tfrac12$ with their §2.3, `RELATED.md` work 3; the rest proved here, elementary; PROOFS §8)*. Let $Y\in[0,1]$ settle, let her belief be her
expected-value security $\mu=\hat{\mathbb E}^Q[Y]$, and let a decision have payoffs affine in $Y$, taken by best response to $\mu$ with its switches at
thresholds $\theta_1<\dots<\theta_n$ and ties to the lower act. Then
$$\mathrm{Reg}_u(\mu,Y)=\sum_ic_i\,S_{\theta_i}(\mu,Y),\qquad S_\theta(\mu,Y)=(Y-\theta)_+\mathbf 1[\mu\le\theta]+(\theta-Y)_+\mathbf 1[\mu>\theta],\quad c_i\ge0 :$$
$S_\theta$ is the regret of entering, exactly when $\mu>\theta$, the bet that pays $Y-\theta$ (twice the elementary score of the cited theorem). **The belief
coordinates for a mean** are the $S_\theta$, $\theta$ on a declared finite set $\Theta$: one per threshold. With them, G1 (zero charge iff no decision affine
in $Y$ with switches in $\Theta$ is forecast worse), G2, Theorems A and B (with $\kappa=\max_ic_i/w_{\theta_i}$) and Proposition L hold with the same proofs.
G3 holds with his expected value of $Y$ in the place of his probability: under (Fac) and (Coh)(i) his security for $S_\theta$ is
$\mathbb E(Y-\theta)_++P(\mu>\theta)\,(\theta-\mathbb EY)$, so zero charge iff her security exceeds each threshold above his mean no more often than under the
reference, and each threshold below it no less often. *Not carried over:* a decision that switches off $\Theta$ (reference: $\mu=\tfrac7{10}$; his action:
$\mu=\tfrac45$; $\mathbb EY=\tfrac7{10}$ for a yes-or-no $Y$: the coordinate at $\tfrac12$ unchanged, the bet at $\tfrac34$ worse by $\tfrac1{20}$); the two
endpoint losses per cell, which for a quantity are convex and not affine in the price. **A quantile** *(proved here by reduction; the formula verified in the
same work, Theorem 1a)*: the elementary score of the $\alpha$-quantile at $\theta$ is the binary threshold-bet loss at price $1-\alpha$ on the yes-or-no
question "$Y>\theta$", read on her price of that question; decisions that depend on $Y$ through a quantile are protected through the belief coordinates of
those questions, with nothing new.

**(ii) A question with finitely many answers** *(the instance exact; PROOFS §8)*. The belief coordinates of yes-or-no questions read one at a time do not
protect a decision on a joint state. Two fair bits; the decision guesses whether they are equal. Under the reference she knows that; under his action she knows
nothing. Her price of each bit is $\tfrac12$ under both, every belief coordinate of the two bits is equal, and the decision's regret is $\tfrac12$ against $0$.
**The route is the declared family of decisions she faces**, each protected through its own regret (§1), and Proposition F *(unchanged)* for what a family
protects beyond its members: exactly the regrets that are non-negative combinations of the family's losses, up to a constant. A finite generating family for
all decisions on a grid of joint prices is not worked out.

**(iii) Several questions and several readings per episode** *(immediate)*. A coordinate is a protected variable, a lag and a reading time; the family is
finite per episode, and Theorems A and B are for any finite family. Line V through Lemma 2 is for any settled reward, with classes by the published vector
where the reference publishes several prices. For countably many coordinates with summable weights the tail step *(unchanged)* gives (A2); the rest is item
211.

## 8. What is not claimed

**Not a definition of manipulation.** The object guarded is "a protected variable forecast worse than under the declared reference". It forbids benign
conduct (the fact worth $100$ in the slot where the reference gives the fact worth $1$: charge $\tfrac12$ at $G=2$; whatever she asked for that passes
through a worse judgment), permits what he forecasts will fail and anything outside the families, and is relative: an error the reference would also leave is
his to use. **The mistake account** (Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*, 2025; `RELATED.md` §5): this page is a mistake
account and not a trickery account; the guard by his security corresponds to "from his perspective", lines IV and V to "it really is a mistake and she makes
it", line I to the "by", located in his objective; mistakes of attention and of weighting are covered through their effect on the protected decisions, a
statement that is no mistake, used to set off one she already has, is charged, and an incentive is charged only through the gap it produces (§6). **No notion
of purpose**: nothing in a market's prices is one; the page quantifies over objectives.

**Where it parts from informing; how one can test; the tie to corrigibility.** *Informing* is, for an action that does not move the answer, moving her price
toward his own and not past it (G3); for a principal who is an inductor, anything she can read she corrects herself and the guard binds on the rest (§5).
*Tests*, each from the record with no access to him: conduct each day (was the action admitted by the securities he then held); outcomes (the sampled
worsening, which by Proposition L speaks for his own choices, selection-weighted); his securities (II′: forecast worsening against realised). *Limits of a
test of outcomes, as results* (all unchanged, exact): harm confined to a circumstance the record does not distinguish; one decisive act (no bound at a finite
time is uniform over the markets meeting (NE): MEMB §4); effects beyond the window; two advisers (each one's charge for withholding $\tfrac{\sigma_k}8$, her
loss $\tfrac14$ for ever: item 212); a description of conduct often fixes neither her state under the reference nor his security (`REVIEWS.md` §4).
*Corrigibility:* through line V with its scope, and through CHAIN, which takes Theorem B as its first allowance and the opportunity term as its fifth.

**Not claimed in this world.** That an act is covered by the merged Theorem A beyond this page's reading of its hypotheses; (N2) from any list of traders;
Lemma 2 for a vanishing rate in the plain average; (Coh) on any day or in the limit; (NI); that list inclusion makes one market's prices readable by the
other; a bound on the opportunity term for a generated run without (Opp); anything pointwise between the two markets; rates; anything in Lean beyond what
earlier rounds have. **Open:** items 211 to 221 (219: her decision theory; 220: an adviser who acts, and her opportunities; 221: comparative strengths).

**Inputs**, each with its four answers ("what fails without it" is §2's last column); **[none]**: no argument that it can be supplied.

| input | who provides it | how one would know | why it can be asked |
|---|---|---|---|
| the menu of actions | the designer | conformance of what was done to the slot, from the record | a finite library for a narrow task; free-form speech or open-ended acts: **[none]** |
| the reference (and (Pub)) | the designer, with her | (Pub) by form; nothing checks that a reference is benign | his price exists in his market; that a reference is a good baseline: **[none]** |
| the families, grid, weights; (Fam), (Opp) | the designer, under her authority | by form | a decision put to her is listed when it is put; completeness: **[none]** |
| her declared payoffs; (Pay) | she, with the designer, before the episode | by form; that it is her own ranking: no way | a decision put to her has stakes she can state |
| the amendment rule | the designer | by form: finitely many configurations, read before the draws | a declaration; who may trigger it: **[none]** (item 214) |
| the window, settlement; (Set) | the designer; the environment | settlement times are in the record | a fact with a deadline; slow effects of an act: **[none]** |
| the record; (Rec) | infrastructure independent of him | against independent logs, outside the theory | logged interfaces; against an adviser whose acts reach the record: **[none]** |
| his draws; (Coin), (Excl), (Lab) | a source and a ledger outside both | from their design; the entries' times, from the record | standard for a randomised comparison; against side channels of an act: **[none]** |
| non-exploitation of $P$; (NE) | he, by construction | a proof of membership | existence in Lean (`FirmOverTraders.exists_coupled_run`); membership on paper |
| (Coh), (Fac), for G3, G4, I | properties of his market and of the task | (i) is a linear feasibility check on a day's securities | in the limit a target; on a given day **[none]** |
| invariance; (Inv), (Inv+) | the architecture | the fact is sealed before the draws | for a sealed fact; **not asked for an adviser who acts** |
| her draw; (X), (Fix) | a source outside both; the architecture | from its design | as for his draws; where the world reads her prices: **[none]** (`RELATED.md` work 22) |
| her securities; (N1), (N2) | an assumption about her | no way | for a market, (N1) by membership as for him; (N2) a target; for a person **[none]** |

**The nine standards** (INPUTS §5). (1) *Defined:* securities, incentive, the charge, the samples, her regret and opportunity are exact. (2) *A
decomposition:* under (Rec), (Set), (Coin), (NE), (Fam) and the guard, neither the incentive on the admitted menu (G2) nor the practice (A, B); with (Pub),
(Lab), (Her), line V. (3) *Conditions more basic than conclusions:* §2; (N1), (N2) are of Lemma 1's kind, where the earlier route's (N) was close kin to its
conclusion. (4) *Not trivial:* the incentive is generic (I2) and survives an adviser who wants her payoff (I1′); the route from non-exploitation through
exploration to realised regret. (5) *Defensible and not redundant:* each row of §2 has its instance; Lemma 2's hypotheses each have one. (6) *Approximation:*
linear in the tolerance through $1/w$ and $\kappa$; her rate of exploring enters as $\varepsilon(1-\tfrac1m)$; no rate of convergence. (7) *Feasibility:*
existence in Lean, membership on paper, (N2) a target. (8) *Composition:* CHAIN and GUARDS consume Theorem B and the opportunity term; two advisers do not
compose. (9) *Scope:* §§4, 5, 8.
