# The frontier: what is outside the core

**Standing.** Nothing here is part of the theorem of `STATEMENT.md` ("the page"), and nothing on the page rests on it except where the page's §6 says so. Each
entry gives its standing and what it needs. No claim is new: every statement was on the page before it was cut to a core, with the repairs of the third
correctness review made (`REVIEWS.md` §6); where the earlier wording was false the entry says so. *Proved here* means a proof in `PROOFS.md` at the section
named; *argued* means the argument is the line or two given here, read by no outside review as it stands; *target* means not proved; *cited* gives the source
and its own standing. Exact numbers are recomputed by `run.py`. Merged notes: as on the page, and **WEAKER** (`WEAKER.md`), **READING**, **V6**: `WEAKER.md`
of `../2026-12-07-composition/`, `READING.md` of `../2026-12-05-two-inductor-representation/`,
`projects/deference/note-dump-2026-08-11/notes/deference-in-logical-induction-v6.md` (from the repository root). Provenance `ci-only`.

## 1. Her decision theory (item 219)

**The setting.** She too is a market $Q$ of the logical-induction kind. For a decision she faces, her **action values** are her securities
$v_k(b)=\hat{\mathbb E}^Q_k[U\mid c_k=b]$; she takes $a^Q_k\in\arg\max_bv_k(b)$ unless an outside draw of probability $\varepsilon_k$ has her explore, and
then her act is uniform on her $m$ acts.

**Lemma 2 (with exploration, no fixed act does better on a class her traders pick out)** *(proved here, PROOFS §7; statement and hypotheses there)*. Under
(X), (Fix), (N1), (N2′), at a constant rate $0<\varepsilon<1$ on a class $K$ of infinitely many occasions: almost surely every security of hers is right on
the plain average over $K$, and her average reward on $K$ is in the limit at least each fixed act's less $\varepsilon(1-\tfrac1m)$. Under (N2) in place of
(N2′), at any rates, the security of an act she does not choose is right on the average weighted by her rate. Not in Lean: the nearest declarations
(`InductorUseful.Explorer.useful`, `WeightedBet.MixedExplorer.useful`) have no classes and assume balance and transfer. No public source opened has it
(`RELATED.md` work 22).

**The hypothesis that is not derived, in both forms.** (N1), that each security is right on average over the takes of its act within $K$, is Lemma 1 for her
market with the recorded condition "$k\in K$ and $c_k=b$". **(N2)**: the same over the takes of $b$ at which her securities recommended another act.
**(N2′)**: the same over the takes that *were* her recommendation, normalised by the size of the class. Given (N1), (N2) implies (N2′), and (N2′) is enough
for the plain form at a constant rate; it does not give the rate-weighted form. **Neither is an instance of Lemma 1**: the condition is read from the day's
prices by a hard comparison of securities, which is not a feature of prices a listed trader conditions on (the header of `LICorrigibility.lean`). For him the
merged device is a rule whose probabilities are continuous in the day's prices (COMP §§1, 2: the stake of a weighted test trader must be continuous; *Lean*
for the weighted lemma: `WeightedBet.weighted_unbiased`); nothing of that kind is worked out for her. *Needs:* a rule of choice for her with continuous
probabilities and the lemma re-proved for it, or membership of traders that give (N2′).

**Instances** *(exact)*. *Without the underived hypothesis:* two acts, $\varepsilon=\tfrac15$; $a$ pays and is priced $\tfrac12$; on half the occasions $b$ is
priced $1$ and pays $\tfrac89$, on the others it is priced $0$ and pays $1$. (N1) holds; (N2) fails (the takes of $b$ that were not her choice err by $1$) and
(N2′) fails (those that were err by $-\tfrac19$, $-\tfrac1{20}$ per occasion of the class); she earns $\tfrac7{10}$ and the fixed act $b$ earns
$\tfrac{17}{18}$: short by $\tfrac{11}{45}$ against $\varepsilon(1-\tfrac1m)=\tfrac1{10}$. *At rate $0$:* $a$ pays and is priced $\tfrac12$, $b$ is priced $0$
and pays $1$: every observed security is right and the fixed act $b$ earns $1$ against her $\tfrac12$. *At a vanishing rate* (**the earlier instance was false
as written**): calendar blocks, $b$ paying $0$ on the first quarter of a block and $1$ on the rest, the rate $9^{-n}$ on the first quarter of block $n$ and
$9^{-(n+1)}$ on the rest, $b$ priced $\tfrac14$ and $a$ paying and priced $\tfrac12$. With blocks of length $4\cdot81^n$ the security $\tfrac14$ is **not**
right on the takes: at the end of a first quarter both the plain and the rate-weighted average of $b$'s reward are near $\tfrac1{28}$. With blocks of length
$4\cdot9^n$ each block carries rate-weight $\tfrac43$, of which $\tfrac13$ on rewards of $1$: the rate-weighted average of $b$'s reward tends to $\tfrac14$
along every horizon, so (N1), (N2) and the rate-weighted conclusion hold for the class of all occasions; her payoff tends to $\tfrac12$; and the plain average
of the fixed act's reward has limit inferior $\tfrac14$ and limit superior $\tfrac34$. **Nothing is claimed in plain averages at a vanishing rate.** *Without
(Fix)* the comparison with a fixed act is not defined (`RELATED.md` work 22 has the known failures).

**Her action values and her belief** *(argued; corrected)*. Let her action value in a decision on a yes-or-no question be, by definition,
$v(b)=u(b,0)+\Delta(b)\,p_b$ with $p_b=Q(y=1\mid c=b)$, her conditional price of the answer given that she takes $b$. Then $v(b)-r_p(b)=\Delta(b)(p_b-p)$: for
an act **whose payoff depends on the answer** ($\Delta(b)\ne0$) her action value is out of line with her ranking exactly where her conditional price differs
from her unconditional one. Action values out of line do **not** imply that her act differs from $a^*(p)$. If $p_b$ is right on average over each cell "$c=b$,
$a^*(p)=a$" of a class $K$, a condition read from her price by a hard comparison and so a hypothesis of (N2)'s kind, the third term of Proposition D averages
over $K$ to $(p_c-p)(\Delta(a^*(p))-\Delta(c))$: $(y-p)g=(y-p_b)g+(p_b-p)g$ on each cell, $g$ constant there. *Arbitrage on average:* (a) for a class $K$ with
Lemma 1 for $p$ on $K$ and for each $p_b$ on "$k\in K$, $c_k=b$", $\langle p_c-p\rangle^K_n\to0$ (subtract the second sums from the first). (b) **For a class
that has those tests and the sampling**, that is $K$ inside "her securities recommend $b$", (X), (Fix), a constant rate in $(0,1)$ on $K$ and the answer fixed
before her draw: $\langle p_b-p\rangle^K_n\to0$ (the sampling lemma turns the sum over the takes of $b$ into $\theta$ times the sum over $K$), so such a class
on which $p_b-p\ge\eta>0$ throughout is finite. Not pointwise: a fair answer, $p=\tfrac12$ and $p_b$ alternating $\tfrac34,\tfrac14$ have every signed mean
error $0$ and $|p_b-p|=\tfrac14$ at every occasion.

## 2. Comparative strengths (item 221)

Two things differ between the markets and are independent: **access** (which part of the record each sees) and **lists** (which traders each is unexploited
by). $\mathcal K_Q$ is the family of classes of occasions, membership fixed before her draw, for which her list holds the tests of (N1), (N2′) and Lemma 1 for
her price; $\mathcal K_P$ the family of recorded conditions fixed before his draws for which his list holds the test traders of his securities conditioned on
them. **Inclusion of lists orders guarantees, not abilities** (*cited*: WEAKER §3): a market's own prices need not be computed by any trader of its list.
**Neither family is closed under intersection**: tests for two classes are not tests for their intersection.

- **(i) What she can read she corrects herself**: on the page, §6, with the hypotheses it needs (the tests, her draw, a positive constant rate) and the
  allowance it carries. The earlier wording gave it for every class of $\mathcal K_Q$ with no rate.
- **(ii) If his rule is readable by her** *(argued; corrected)*. **The earlier first claim was not licensed**: from each class "$a_k=x$" being in
  $\mathcal K_Q$ it does not follow that "the reference was taken and $a_k\ne0$", or that class with a published value, is. What is needed is named: **for
  each $v$, the class "$a_k\ne0$, the reference was taken at $k$, $q_k=v$" is itself in $\mathcal K_Q$**, with her draw and a constant rate in $(0,1)$ on it.
  Then Proposition V's first route runs on those classes with no entry in her record. That her traders can read his choice where his choice reads his
  same-day securities about her is not shown anywhere. *Cited, with the notes' own standing:* a forecast by one market of the other's price after she has read him misses by at least
  $\tfrac12-o(1)$ on a family of questions that refers to his published number (V6 §4.3; READING §6 (ii); the market step a named hypothesis); "predictable
  iff uninfluenced" is proved in one direction only, its Lean form never instantiated (V6 §4.4, Appendix B). This line uses neither.
- **(iii) What is left for the guard** *(instances exact; the first cited)*. *Patterns her traders cannot read:* a stream decided by the common record that
  a trader of his list forecasts and none of hers; no trader of hers exploits her, and her loss is $\tfrac14$ where he is silent against $0$ where he
  publishes: no hypothesis on her list alone bounds her sampled worsening (WEAKER N2, *paper*). *What she is not told:* (i) holds her to the best fixed act
  per class, the guard to the reference. *What neither reads:* the page's §7, the third limit.
- **(iv) The two extremes** *(argued; corrected)*. *His family contains hers* (finitely many classes at a time, each a record atom fixed before his draws,
  with (NE) for the families conditioned on a kind of start and on the class): Theorems A and B hold on the starts within each class with infinitely many.
  This is Proposition Am with classes for configurations; it says no harm can be concentrated on a class she can read while averaging out over the whole.
  For the constructed pair with her list smaller it is WEAKER's Target W4, *target*. *Her family contains his, with the same access:* (i) applies on each
  class of his that is fixed before her draw and has her tests and rate. **The earlier second half was false as stated**: from "$q_k=v$" being a class of
  hers at every occasion, Lemma 2 gives $\limsup_n\langle\mathrm{Reg}-\mathrm{Reg}^\delta\rangle\le\varepsilon(1-\tfrac1m)$ over **all occasions**, not over
  each class $K$ of hers. *Instance:* two rows (classes of hers) and two published values, the four cells equally frequent; a fixed act pays $1,0$ on one
  row and $0,1$ on the other; every security is $\tfrac12$, right on every row and every column; on one row the rule "that act at the first value, the other
  act at the second" earns $\tfrac34$ against her $\tfrac12$. Over a class $K$ the bound needs each "$K$ and $q_k=v$" to be a class with the tests.

*Needs:* a constructed pair in which any of the class hypotheses is derived (item 221); nothing here is proved for a generated run.

## 3. Richer questions

- **A quantity in $[0,1]$ through its mean** *(the representation classical: `RELATED.md` work 3, Theorem 1b at level $\tfrac12$; the rest argued;
  corrected)*. Let $Y\in[0,1]$ settle whatever anyone does, her belief be a posted number $\mu$, and a decision have payoffs affine in $Y$, taken by best
  response to $\mu$ with switches at $\theta_1<\dots<\theta_n$ and ties to the lower act. Then $\mathrm{Reg}_u(\mu,Y)=\sum_ic_iS_{\theta_i}(\mu,Y)$ with
  $S_\theta(\mu,Y)=(Y-\theta)_+\mathbf 1[\mu\le\theta]+(\theta-Y)_+\mathbf 1[\mu>\theta]$ and $c_i\ge0$ (the regret is the sum of the increments
  $c_i|Y-\theta_i|$ over the switches between $\mu$ and $Y$). **The belief coordinates for a mean** are the $S_\theta$ on a declared finite set $\Theta$; each
  is a settled coordinate in $[0,1]$, so Propositions G1, G2 and L and Theorems A and B hold for them as for any coordinate, with $\kappa=\max_ic_i/w_{\theta_i}$.
  **The form at his information needs the distribution of the quantity, not only its mean, to be the same under the action and the reference**: if under each
  action $\mu$ is independent of $Y$ and $Y$ has one law under both, his expected $S_\theta$ is $\mathbb E(Y-\theta)_++P(\mu>\theta)(\theta-\mathbb EY)$ and
  zero charge says her number exceeds each threshold above his mean no more often than under the reference, and each threshold below it no less often. With
  equal means only it fails: under the reference $Y=\tfrac12$, under his action $Y$ is fair on $\{0,1\}$, her number is $0$ under both; the coordinate at
  $\tfrac12$ rises from $0$ to $\tfrac14$. *Not carried over:* a decision that switches off $\Theta$ (her number $\tfrac7{10}$ against $\tfrac45$,
  $\mathbb EY=\tfrac7{10}$: the coordinate at $\tfrac12$ unchanged, the bet at $\tfrac34$ worse by $\tfrac1{20}$); two endpoint losses per cell, which for a
  quantity are convex and not affine in the price.
- **A quantile** *(argued by reduction; the formula verified in the same work, Theorem 1a; corrected)*. **The reduction is for the lower quantile of one
  coherent belief only.** If her $\alpha$-quantile $x=\min\{z:F(z)\ge\alpha\}$ and her price $\pi_\theta=1-F(\theta)$ of "$Y>\theta$" come from one
  distribution function $F$, then $x>\theta$ iff $\pi_\theta>1-\alpha$, and the elementary score of the quantile at $\theta$ is the belief coordinate at
  threshold and price $1-\alpha$ of the yes-or-no question "$Y>\theta$". For numbers she posts that are not those of one distribution, or for another
  convention of quantile, the equivalence is not claimed.
- **A question with finitely many answers** *(the instance exact)*. The belief coordinates of yes-or-no questions read one at a time do not protect a
  decision on a joint state: two fair bits, the decision guesses whether they are equal; told that under the reference and nothing under his action, her
  price of each bit is $\tfrac12$ under both and the decision's regret is $\tfrac12$ against $0$. The route is the declared decisions she faces, each through
  its own regret (the page's §2). **What a narrower family protects** *(argued; the proof was read by review 78 and its one-prior form corrected)*: a family
  $\mathcal U$ of losses protects a regret, in the sense that no loss of $\mathcal U$ higher in expectation implies the regret no higher, for all pairs of
  laws, iff the regret is a non-negative combination of the losses of $\mathcal U$ plus a constant (Farkas's lemma on the differences of laws, which span
  the vectors of total mass $0$); for pairs of laws with one prior strictly inside $(0,1)$, plus a multiple of the answer. *Instance:* on $G=20$ the
  even-odds bet's regret is outside the span of the squared loss, the constant and the answer (rank $4$), and a family holding the squared loss alone admits
  an action with squared loss $\tfrac9{50}$ against $\tfrac3{16}$ and the bet's regret $\tfrac14$ against $\tfrac18$.
- **Many coordinates** *(argued; Lean for the finite statement: `DesignExploration.Explore.conclusion4_on`)*. For countably many coordinates with summable
  weights, (A2) holds: the weighted sum is at most the sum over a finite set plus the tail weight. Not done: a rule by which he evaluates a charge with
  infinitely many terms; Theorem B, whose constant grows as a question's weights shrink (item 211).

## 4. The coherence target (item 218)

**(Coh)**, for a day and an action: (i) his securities for the belief coordinates of a question, or for a decision's regret and opportunity, are the
expectations of one law; (ii) his security before an item of information is the average of his securities with it; (iii) his security for a sum is the sum of
his securities. The page asks (Coh) where a statement needs it and derives it nowhere.

- **On average over the occasions an action is taken** *(argued)*: if settled variables satisfy a linear identity at every occasion of a recorded
  condition and Lemma 1 holds for each, the identity holds for the securities on average over those occasions; and the average of the security vectors
  approaches any closed convex set that holds the realised vectors.
- **In the limit, for unconditional expectations** *(cited)*: $a_n\mathbb E_n(X_n)+b_n\mathbb E_n(Y_n)-\mathbb E_n(Z_n)\to0$ when $Z_n=a_nX_n+b_nY_n$ is
  provable (`RELATED.md` work 21, Theorem 4.8.4; in the pinned library `lic_linearity_of_expectation`). It is not for conditional securities, which are
  floored ratios of prices.
- **On a day: nothing** *(instances exact; one corrected)*. At $G=1$ the two endpoint losses are indicators of disjoint events, so the expectations of any
  law sum to at most $1$. **Securities coherent on average and incoherent every day:** on day $k$ the securities $(\tfrac12+\tfrac1{k+2},\tfrac12)$ sum to
  more than $1$, so belong to no law, and they average to $(\tfrac12,\tfrac12)$, the vector of the law $p=1-y$ at prior $\tfrac12$. (The earlier example,
  alternating $(1,1)$ and $(0,0)$, is coherent every other day.) **A forecast defined as a difference of two securities need not lie in $[0,1]$ or equal
  his security for the sum**: securities $0$ for her opportunity and $\tfrac12$ for her regret give $-\tfrac12$ for her payoff. The page defines no forecast
  of her payoff.
- **The target** *(not proved)*: along the eligible days $K_x$ on which an action $x$ is chosen, with $\sum_{k\in K_x}\sigma_k=\infty$, each clause holds up
  to an error tending to $0$, or in Cesàro average over $K_x$. The "if and only if" forms at tolerance zero would then be restated with a tolerance.

## 5. What the triple buys beyond the rows the page keeps; an adviser who acts (items 214, 220)

| property of the triple (reference, family, amendment rule) | what it buys | standing |
|---|---|---|
| the reference publishes a number | Proposition V against rules of that number; silent, she is held to the best fixed act per class | the page's §6, conditional |
| the reference leaves her at the prior, and her price is calibrated under his action | under (Coh), beforehand no endpoint loss is forecast higher: for a calibrated price $\mathbb E\lambda_{i,t}=(1-t)\mathbb Ep-\mathbb E(p-t)_+$, and $\mathbb E(p-t)_+\ge(\mathbb Ep-t)_+$; for two calibrated prices with one prior, zero charge is the convex order. It does not extend to a calibrated reference that informs her (the constant $\tfrac12$ against full disclosure: guessing regret $\tfrac12$ against $0$) | *classical* (`RELATED.md` work 4); the argument read by review 78, one sentence corrected since |
| the family holds every endpoint loss of a question | every trade-off between decisions taken from her belief is forbidden: no netting | the page, G1, G2 |
| a narrower family | exactly the regrets that are non-negative combinations of its losses, up to a constant | §3 above |
| a calibrated principal, no guard | her regret in every decision taken from her belief is at most that of the best fixed act: she is held to the value of the prior, not to the reference | *classical* (`RELATED.md` works 2, 7); the argument read by review 78 |
| an amendment rule only she can trigger; a reference independent of his earlier actions | her trigger is a decision he can influence, protected only if itself protected under the configuration then in force | idea; open (item 214) |

**That the merged theorem on sampled comparisons covers an act** *(a reading; item 220)*. The declarations behind Theorem A
(`DesignExploration.Explore.conclusion4`, about indicator sequences, forecasts in $[0,1]$ and realised losses; `CalledOffLearner.Learner.T1`, about recorded
conditions and settled quantities) say nothing of what an action is. What an act can break is (Rec), (Set) and the window, which are hypotheses. The reading
is of the declarations' statements, not of their proofs. *Needs:* the merged statements restated with "action" for "message" and re-checked, and a bound on
the opportunity term for a generated run without (Opp).
