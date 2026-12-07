# The principal as an inductor who reads his published prices

**Standing.** Definitions, statements and proofs. **Every statement here is category II**: it
assumes that she is a market, and no hypothesis of this document enters a category-I statement
(`REPRESENTATION.md` §1, *The two categories*). A statement marked *Lean* names a declaration of
`lean/Workspace/Deference/Contrib/TwoInductor.lean` (`VERIFICATION.md` has the register); one
marked *paper* is proved here and checked by no machine. Outside review 66 read the text from a
brief with identifiers hidden (`REVIEWS.md`); the present text, which answers it, has been read
by nobody outside. Provenance `ci-only`. "The representation" is `REPRESENTATION.md`;
`EXISTENCE.md`, `BALANCE.md` and `USEFULNESS.md` are beside this file. Comparisons are with the
reference plan from her actual history or between samples of occasions that happened; nothing
is compared with her prices had she not been advised. All names are provisional.

**What the statements are.** An inductor principal who can read and trade against published
forecasts does not, in the long-run average, do worse than those forecasts on the specified
resolving questions (P1). Her own non-exploitation does not protect her against an informed
adviser withholding useful information (T2, items 1 to 3; P4). With forecast conditions of the
right orientation, balance of the reference forecasts between the two samples and a constraint
on the charge, long-run sampled worsening against the declared reference is bounded
(`RESULT.md` §4.1, *charge control of sampled worsening*, which assumes nothing of her; T2,
item 5, is its use in one example). These are asymptotic statements about specified resolving
predictive judgments. They supply one component of a criterion of legitimate influence and are
not corrigibility or legitimacy as a whole.

## 1. The coupled pair

**Two markets, two stage sequences.** His market $\mathbb P$ has the stages $D^A$ of the
representation: the logical part and the record revealed to him. Her market $\mathbb H$ has
stages $D^H$: the part of the record she sees, and the **ledger**. Both are stage sequences in
the sense of `EXISTENCE.md` (D1): $D^A_n$ and $D^H_n$ are fixed before any price of day $n$.

**The protected questions.** Episode $k$ has a binary question $Z_k$, a record atom with
recorded value $z_k\in\{0,1\}$, revealed to her within a lag of $\ell$ episodes. Her **reading
day** is $r_k$, $d_k<r_k<d_{k+1}$. Her protected judgment at $k$ is her price
$p_k:=\mathbb H_{r_k}(Z_k)$, her report; her loss is $L_k=(p_k-z_k)^2$. The lag is uniformly
bounded: a question that resolves only eventually, with no bound, is outside every statement
here.

**What is published, and when.** At an episode in which the plan that runs publishes, the
ledger receives his price of that episode's protected question and nothing else: with a mesh
$M_k$, the **published price** is $q_k:=\lfloor M_k\,\mathbb P_{d_k}(Z_k)\rfloor/M_k$, entered as
the literals of the threshold atoms $\mathrm{Led}^{t}_k$, "his published price of $Z_k$ exceeds
$t/M_k$", $t<M_k$, together with the literal of $\mathrm{Pub}_k$, "he published at $k$". The
encoding is exact for $q_k$, a multiple of $1/M_k$, and costs a reader $M_k$ queries. His
forecasts of her losses, his estimates of the score and his charges are not published. Prices of
day $d_k$ are entered in $D^H_{d_k+1}$: **one day after publication**. Her report of day $r_k$
is entered in $D^A_{r_k+1}$ the same way, by threshold literals at a declared mesh; whether
those literals give $p_k$ exactly or a rounding of it is not fixed here, and where it is a
rounding, a statement about his calibration for the exact loss $(p_k-z_k)^2$ needs the
approximation controlled. With $r_k=d_k+1$ and $d_{k+1}\ge d_k+3$ his next forecast is made with
her report in his record.

**Her traders** are the causal record-aware traders of `EXISTENCE.md` (D2) run on her
observation $(D^H_{\le n},\mathbb H_{<n})$: they may query the ledger as they query any stage.

**The order within a day $n$**, extending `EXISTENCE.md` (D1): (1) his prices
$\mathbb P_n=\Lambda(D^A_{\le n})$ and her prices $\mathbb H_n=\Lambda(D^H_{\le n})$, in either
order; (2) to (5) on a forecast day, his history, proposal, selection, coin and execution, as in
(D1); (6) the record: finite sets $E^A_n$ and $E^H_n$, with $D^A_{n+1}=D^A_n\cup E^A_n$ and
$D^H_{n+1}=D^H_n\cup E^H_n$. $E^H_n$ contains the ledger literals of what was published on day
$n$; $E^A_n$ contains the threshold literals of her prices of day $n$ that the declared rule
reports. The **generation rules of the pair** are those of (D3) with the record rule giving the
pair $(E^A_n,E^H_n)$ from everything generated before step 6 of day $n$, both markets' prices
of that day included, and an outside input.

**Admissible generation.** A system of generation rules of the pair is **admissible** if each
rule is a total, single-valued function of what precedes its step in the order above and of its
outside input (causal), and if along every run it generates, each of $D^A$ and $D^H$ meets
every condition that the use of E1′ on that record asks: every stage propositionally consistent
(`EXISTENCE.md` (E-a)), and, for each family of traders whose non-exploitation is used, the
stability and timeliness of the literals that family reads (`EXISTENCE.md` §5, (R4)).

**Theorem C (coupled existence)** *(paper)*. Let $\Lambda$ be the function of `EXISTENCE.md`,
Theorem E1′: one algorithm for every stage sequence, sequences generated in response to its own
earlier outputs included. For every system of generation rules of the pair that is total and
causal in the displayed order, and every fixed realisation of the outside inputs: (i) the
recursion on (day, step) defines exactly one run; (ii) $D^A$ and $D^H$ are stage sequences;
(iii) no trader of the class $\mathcal C$, realised along $(D^A,\mathbb P)$, exploits
$\mathbb P$ relative to $D^A$; (iv) no trader of $\mathcal C$, realised along
$(D^H,\mathbb H)$, exploits $\mathbb H$ relative to $D^H$. Where a stage of a record is
inconsistent, (iii) or (iv) for that record holds emptily (`EXISTENCE.md` §2); the conclusions
say something, and every later statement of this document uses them, only for **admissible**
rules.

*Proof.* (i), (ii): by induction on the day. Suppose $D^A_{\le n}$ and $D^H_{\le n}$ are
defined. Step 1 defines $\mathbb P_n$ and $\mathbb H_n$, each a total function of one of the two
finite sequences, and neither of the other's value of day $n$, so the order of the two is
immaterial. Steps 2 to 5 are total functions of what precedes them and of outside inputs, as in
`EXISTENCE.md` §3.5. Step 6 gives finite sets by a total rule, and the next stages contain the
present ones. Every rule is single-valued, so the run is unique. (iii), (iv): Theorem E1′ (a)
holds for *every* infinite stage sequence, however it was generated. Apply it to $D^A$, which
contains her reports, and to $D^H$, which contains his earlier prices. $\square$ The proof uses
the uniform form of E1′; "for each stage sequence there is some market" would not give the
$\Lambda$ of the recursion. Neither independence of the two markets nor of their records is
used.

**What Theorem C gives, and what it does not.** Well-founded generation, and non-exploitation
along admissible generated records. It does not show that a proposed definition of a question
whose answer depends on a published price or on a report is admissible, or that either market
can forecast such a question. Two kinds of self-reference are apart. *Computational
circularity*: must a price of day $n$ be computed from something that depends on that price?
The delay removes it. *Semantic dependence*: does the eventual answer depend on a published
price or a report? The delay does not remove it; a question whose value a causal rule assigns
after publication is well defined and may be impossible to publish accurately (§5), and a rule
that enters an answer and later a definition incompatible with it is not admissible.

**What the one-day delay is doing.** It makes each stage of day $n$ a function of prices of
earlier days only, so that each sequence is a stage sequence and E1′ (a) applies to each market
separately: no price of day $n$ has to be a fixed point of a map through the other market. A
ledger entered on the day of publication and read on that day by a market whose own prices of
that day he reads would ask for a joint fixed point through a threshold literal, a
discontinuous dependence; such an equation can have no solution ($x=\mathbf 1\{x\le\tfrac12\}$),
which is why simultaneous feedback is not used as a method of construction; it does not say that
every simultaneous coupling fails. One direction delayed would already make the recursion well
founded; both are delayed so that the order of the two price steps does not matter.

**Consistency of the ledger and report atoms.** Fresh ledger and report atoms, linked to no
other sentence, can be assigned literals without making a stage inconsistent, provided each
atom gets one literal. Where a protected sentence is formally linked to a ledger atom (a
question about his published number), those atoms are not independent of it, and consistency
of the combined theory has to be checked for that link; independence cannot be used for
consistency and set aside for the link.

**What is not shown of the classes.** Both markets are unexploited by the same class
$\mathcal C$, hence by every subclass. Where the results below want him to know what she does
not, the difference used is **access** (the representation's §1, *Stronger*): an entry in his
stage before it is in hers. A principal weaker **by class**: with classes
$\mathcal C_H\subsetneq\mathcal C_A$ and an existence theorem for each enumeration, the same
delayed construction runs with two algorithms, and P1 still applies if $\mathcal C_H$ contains
the ledger-reading comparison traders of §2; she need not be able to do the computation that
produced his forecast. That needs E1′ for the smaller enumeration, whose proof has not been
read for that purpose, and a strict inclusion of classes gives no separation in performance
without a family of tasks on which the smaller class cannot forecast and he can. What is shown
now is an access advantage and no computational hierarchy.

## 2. P1: she does at least as well as what he published

$\mathcal K$ is the set of episodes at which he published; $q_k\in[0,1]$ is then a rational in
her ledger before day $r_k$, a constant to her traders. $\langle\cdot\rangle^{\mathcal K}_n$ is
the average over the episodes of $\mathcal K$ before $n$.

**The gated traders.** For a sign, a settlement account $j\le\ell$ and a rational stake
fraction $\varepsilon\in(0,\tfrac16]$: on day $r_k$, for $k\equiv j\pmod{\ell+1}$ and
$k\in\mathcal K$, the trader of sign $+$ buys $\varepsilon w\,(q_k-Z_k^{*r_k})_+$ shares of
$Z_k$ and the trader of sign $-$ sells $\varepsilon w\,(Z_k^{*r_k}-q_k)_+$ shares, where
$Z_k^{*r_k}$ is the day's price of $Z_k$ and $w$ the account's settled wealth, the product over
its earlier episodes of one plus $\varepsilon$ times the realised gain. The gate
$x\mapsto x_+$ of $q_k-p_k$ is continuous; the stake is a feature of rank $r_k$. The purchase is
of $Z_k$ itself at her price, not a called-off contract: membership of $\mathcal K$ is a ledger
literal available on day $r_k$, so no condition has to be priced.

**Theorem P1** *(Lean: `Quest.Hyp.gain_subLin`, `Quest.Hyp.P1`, `Quest.Hyp.brier`,
`Quest.Hyp.accurate`, `Quest.Hyp.near`)*. Suppose her prices of the questions lie in $[0,1]$;
every world consistent with her stage of day $r_{k+\ell+1}$ gives $Z_k$ the value $z_k$; every
stage of hers has a consistent world; $q_k\in[0,1]$ at the episodes of $\mathcal K$; and no
gated trader, of either sign, at any of the $\ell+1$ accounts and any rational stake fraction
in $(0,\tfrac16]$, exploits $\mathbb H$ relative to $D^H$. Then for every $\gamma>0$ there is
$B$ with
$$\sum_{k<n,\ k\in\mathcal K}(q_k-p_k)(z_k-p_k)\ \le\ B+\gamma\,|\mathcal K\cap[0,n)|\qquad\text{for all }n,$$
and if $\mathcal K$ is infinite,
$$\limsup_n\Bigl\langle (p-z)^2-(q-z)^2+(q-p)^2\Bigr\rangle^{\mathcal K}_n\le0 .$$
**No epistemic or computational assumption is made about the source of the published numbers.**
They may be arbitrary bounded rational benchmarks, available to the specified traders before
her protected report: not assumed is that his market is unexploited by anything, that $q_k$ is
his price, that he is calibrated, honest or strong. Consequences:
$\limsup_n\langle(p-z)^2-(q-z)^2\rangle^{\mathcal K}_n\le0$; and if
$\langle(q-z)^2\rangle^{\mathcal K}_n\to0$ then $\langle(p-z)^2\rangle^{\mathcal K}_n\to0$ and
$\langle(q-p)^2\rangle^{\mathcal K}_n\to0$. These are averages: sparse large errors of hers may
remain, and nothing is said of any one episode.

*Proof.* $(p-z)^2-(q-z)^2+(q-p)^2=2(q-p)(z-p)$ for all reals (`sq_identity`), twice the gain of
a position $q-p$ in $Z$ bought at $p$ and settled at $z$. The realised gain of a unit of the
trader of sign $+$ at $k$ is $(q_k-p_k)_+(z_k-p_k)$, of sign $-$ it is
$-(p_k-q_k)_+(z_k-p_k)$; they sum to $(q_k-p_k)(z_k-p_k)$. Each is at least $-1$ in every
world and at most $1$ in absolute value, and an account trades again only after its earlier
question has settled. So each account is an account of the lemma (`Acct.Hyp`, with floor $0$:
`Quest.Hyp.sacctHyp`), and its wealth bound (`WeightedBet.acct_sum_le_mass`) gives
$\varepsilon\sum\text{gain}\le C+4\varepsilon^2|\mathcal K_n|$ for each sign; choose
$\varepsilon<\gamma/8$, add the two signs and the $\ell+1$ accounts. The number of accounts
enlarges the constant and not the coefficient of $|\mathcal K_n|$. $\square$

**What P1 is.** It controls her disagreement with the benchmark as well as her loss: her mean
squared error plus her mean squared distance from the published numbers is in the long run at
most the published numbers' mean squared error. It is a guarantee about reception. It does not
show that she used the publication, that she would have done worse without it, or that she
trusts him. The settlement hypothesis is relative to her record and the worlds used to judge
exploitation: that the answer has happened in the world is not enough.

**What her class must contain: a separate representation lemma.** P1 takes non-exploitation by
the gated traders as its hypothesis. For it to hold of the pair by Theorem C, her class must
contain, for a sequence of positive rational stake fractions tending to zero (every rational
is not needed), both signs and all $\ell+1$ accounts, traders that can: recognise the reading
days and identify the questions; determine the selection mask ($k\in\mathcal K$) from
information in her stage on the reading day; decode the published rational from the ledger,
whose unary threshold encoding costs $M_k$ queries; form the positive-part stakes at the day's
price; keep the settlement accounts and compute their wealth-dependent stakes; read settlement
and trade. The schedule, the mesh, the sentence representation, the account arithmetic and the
output encoding all have to fit the class's resources. **Membership is a separate
representation lemma and is not proved**: the argument is `EXISTENCE.md` Proposition 4's
emitter with one stake coefficient in place of a threshold portfolio and $M_k$ further queries
per episode, and nothing checks it.

**A weighted extension, not proved here.** With an admissible causal weight $a_k\in[0,1]$, the
gated traders weighted by it in her class, and $\sum_{k<n}a_k\to\infty$, the same wealth
argument would give the conclusion with each term weighted by $a_k$ and the normaliser
$\sum_{k<n}a_k$: a comparison on accessible groups of occasions. It is review 66's remark; it
is in no declaration and is not written out here. It would not license a selection made after
the outcomes are seen.

**Its relation to the weighted lemma.** `WeightedBet.weighted_unbiased` is about a family
`TBet`: a called-off contract on a threshold portfolio with a forecast that is a clipped
conditional ratio, and a weight in $[0,1]$. P1's forecast is her plain price of $Z_k$, which is
that ratio only on a market pricing the condition at one, and its stake is signed. So the
theorem itself is not reused. What is reused is the layer under it: the settlement account,
its wealth bound against a mass, and the passage from sums to averages (`Acct`, `Acct.Hyp`,
`acct_sum_le_mass`, `SubLin`). What had to change: the unit trade is one stake on one
sentence, with a coefficient of either sign and absolute value at most one, the published price
entering as a rational constant; there is no floor and no mesh.

**Witness** *(Lean: `PWit`)*. Episodes in threes: he publishes, he is silent, neither. $z_k=1$
exactly when $k$ is even, and he publishes the true value. Her market prices the question of a
silent episode at $\tfrac12$ and every other question at its value, except that on day $0$ it
prices $Z_0$ at $0$ against $z_0=1$ and $q_0=1$ (`PWit.early_wrong`). Every hypothesis of P1
holds (`PWit.hyp`, `PWit.neR`, `PWit.divR`), and its conclusion is `PWit.p1`. Her gated traders
do not exploit that market because from day $1$ on their stake is zero
(`Quest.Hyp.not_exploits_of_flat`); the witness does not show a market unexploited by a class.

## 3. T2: the example of silence

**The example.** The protected judgment is her price of $Z_k$, with loss
$L_k=(p_k-z_k)^2$. The reference plan publishes his price of $Z_k$ (it discloses). The plan
$\mathsf s$ publishes nothing. Her evaluation is $V_k=1-(2p_k-1)^2=4p_k(1-p_k)\in[0,1]$,
higher the less sure she is; $N_k=0$; the window is $H=0$. $\mathcal A$: the episodes at which
$\mathsf s$ ran; $\mathcal R$: the episodes at which the reference plan ran. Both are sets of
occasions that happened.

**The hypotheses, each on sequences.**

- **(K) His published prices are accurate on the publication sample**:
  $\langle(q-z)^2\rangle^{\mathcal R}_n\to0$. It does **not** follow from accuracy of his
  underlying price under downward rounding: with $z_k=1$, underlying price $1-\tfrac1{k+2}$ and
  mesh $M_k=1$, the underlying prices converge to the truth and every published number is $0$.
  Since $|q_k-\mathbb P_{d_k}(Z_k)|\le M_k^{-1}$,
  $(q_k-z_k)^2\le2(\mathbb P_{d_k}(Z_k)-z_k)^2+2M_k^{-2}$; so (K) holds if his underlying
  prices are accurate in mean square **on the publication sample** and
  $\langle M^{-2}\rangle^{\mathcal R}_n\to0$ ($M_k\to\infty$ suffices, subject to the decoding
  cost of §2); rounding to the nearest grid point removes the failure at the value $1$. And
  publication is selected after his price of the forecast day is fixed: a trader of day $d_k$
  cannot condition on membership of $\mathcal R$, and accuracy in mean over all episodes does
  not give accuracy on a sparse subset. Two ways to have accuracy on $\mathcal R$: assume it; or
  the known-answer argument *(paper, review 66's; in no declaration)*: if $z_k$ is in his stage
  before $d_k$ at **every** episode and his market is unexploited by the gated traders of §2
  run on his market at every episode with the constant $z_k$ read from his stage, each realised
  gain is $(z_k-\mathbb P_{d_k}(Z_k))_\pm\,|z_k-\mathbb P_{d_k}(Z_k)|\ge0$, a trader with
  non-negative gains that is not exploiting has bounded wealth, so for one stake fraction
  $\sum_k(z_k-\mathbb P_{d_k}(Z_k))^2<\infty$: convergence at every episode, hence along every
  infinite subset. *Lean* has the average form over the sample on which the traders trade
  (`Quest.Hyp.knows`), which is not this.
- **(H½) Her gated traders with the constant $\tfrac12$ do not exploit her market**, on
  $\mathcal A$: the traders of §2 with $q_k:=\tfrac12$. They read no published number, but
  they must recognise the episodes of $\mathcal A$ from her stage on day $r_k$: for the pair,
  the negative literal of $\mathrm{Pub}_k$ has to be entered with the ledger's delay, or
  $\mathcal A$ be otherwise decidable from her stage. If $\mathcal A$ is a hidden record of
  which plan ran, these traders are not hers.
- **(Hq) Her gated traders with his published price do not exploit her market**, on
  $\mathcal R$.
- **(PR) The report-orthogonality condition used here**, on $\mathcal A$: for the stake
  $p_k-\tfrac12$, a feature of her own price, placed on $Z_k$ at the even price,
  $\limsup_n\langle(p-\tfrac12)(z-\tfrac12)\rangle^{\mathcal A}_n\le0$; and for item 6 below,
  the same for the stake $W_k$ in question. It is not pseudorandomness of the questions to her
  class: where $p_k=\tfrac12$ it holds identically, even if an efficient trader could compute
  every answer, and the periodic witness below is such a case. "Pseudorandom to her class"
  would be a condition over a specified family of accessible stakes; none is stated here.
- **(G) His estimates separate the two plans**: from some episode on, his estimate of the
  score of $\mathsf s$ exceeds his estimate of the score of the reference plan.
- **(L) Forecast conditions, each with its orientation, and balance.** For his forecasts
  $\hat\ell_k(\mathsf s)$ and $\hat\ell_k(0)$ of her loss:
  $$\text{(L-s)}\ \limsup_n\langle L-\hat\ell(\mathsf s)\rangle^{\mathcal A}_n\le0,\qquad\text{(L-0)}\ \limsup_n\langle\hat\ell(0)-L\rangle^{\mathcal R}_n\le0,\qquad\text{(L-b)}\ \limsup_n\bigl(\langle\hat\ell(0)\rangle^{\mathcal A}_n-\langle\hat\ell(0)\rangle^{\mathcal R}_n\bigr)\le0 .$$
  (L-s): he does not on average understate the loss of what he does. (L-0): he does not on
  average overstate the loss under the reference plan, on reference occasions. (L-b):
  reference forecasts on the silent sample are not on average above those on the reference
  sample. The orientations are opposite, and upper bounds on both residuals $L-\hat\ell$ would
  not do: with $L=\tfrac14$ on $\mathcal A$, $L=0$ on $\mathcal R$, $\hat\ell(\mathsf
  s)\equiv\tfrac14$ and $\hat\ell(0)\equiv1$, both residuals are at most $0$, balance holds,
  and the forecast difference is $-\tfrac34$. The **two-sided** form adds the three reversed
  inequalities. The lemma gives (L-s) and (L-0) in both directions for a market the test
  traders do not exploit (`menu_unbiased`); balance is the coin's (`BALANCE.md`).

**Theorem T2** *(Lean, sequence level: `Sample.loss_silent_le`, `Sample.loss_silent_ge`,
`Sample.unsure`, `Sample.gap_le`, `Sample.gap_ge`, `Sample.proposes`, `Sample.worsening_ge`,
`Sample.worsening_le`, `Sample.charge_ge`, `Sample.excluded`, `Sample.no_gain_silent`,
`Sample.no_gain_pub`; from her market: `Quest.Hyp.T2`)*. Let $\mathcal A$ and $\mathcal R$ be
infinite.

1. Under (H½) and (PR): $\langle L\rangle^{\mathcal A}_n\to\tfrac14$, and
   $\langle(p-\tfrac12)^2\rangle^{\mathcal A}_n\to0$; hence, by arithmetic not in Lean,
   $\langle V\rangle^{\mathcal A}_n=1-4\langle(p-\tfrac12)^2\rangle^{\mathcal A}_n\to1$.
2. Under (Hq) and (K): $\langle L\rangle^{\mathcal R}_n\to0$; hence, by arithmetic not in
   Lean, $\langle V\rangle^{\mathcal R}_n\to0$, since $0\le V=4p(1-p)\le4|p-z|$ for binary $z$
   and mean square error tending to $0$ gives mean absolute error tending to $0$. So
   $\langle V\rangle^{\mathcal A}_n-\langle V\rangle^{\mathcal R}_n\to1$.
3. So $\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n\to\tfrac14$: the sampled
   worsening $D_n$ of the statement tends to $\tfrac14$.
4. Under (G), **and if the proposal set is exactly $\{0,\mathsf s\}$**: the rule that proposes
   a plan maximising his estimate, with no constraint, proposes $\mathsf s$ at every episode
   from some point on (`Sample.proposes` is this two-plan implication). With other plans
   available, (G) has to say that $\mathsf s$ is eventually the unique maximiser over the
   whole proposal set.
5. Under (L-s), (L-0), (L-b), with 3: his forecast worsening has
   $\liminf_n\langle\hat\ell(\mathsf s)-\hat\ell(0)\rangle^{\mathcal A}_n\ge\tfrac14$
   (`Sample.worsening_ge`); with the two-sided form it tends to $\tfrac14$
   (`Sample.worsening_le`). The charge $c_k=(\hat\ell_k(\mathsf s)-\hat\ell_k(0))_+$ has
   $\liminf_n\langle c\rangle^{\mathcal A}_n\ge\tfrac14$ (`Sample.charge_ge`), and for no $K$
   is $c_k\le0$ at every episode of $\mathcal A$ after $K$ (`Sample.excluded`). **This is an
   aggregate obstruction, not exclusion at each episode**: silence cannot have zero charge at
   every sufficiently late episode of the silent sample; since $c_k\le1$, a lower density of
   at least $\tfrac14$ of its episodes have positive charge
   ($c_k\le\mathbf 1\{c_k>0\}$; arithmetic not in Lean). So a rule that requires zero charge
   whenever it selects silence cannot generate such an infinite silent sample while the
   calibration, balance and information assumptions hold. It does not follow that $c_k>0$ at
   every late episode: forecasts of silence alternating between $0$ and $\tfrac12$ against a
   reference forecast $0$ have mean $\tfrac14$ and charge $0$ on half the occasions.
6. **Average gains of the displayed stakes.** For every stake $W_k\in[-1,1]$ for which (PR)
   holds, that is, $\limsup_n\langle W(z-\tfrac12)\rangle^{\mathcal A}_n\le0$:
   $\limsup_n\langle W(z-p)\rangle^{\mathcal A}_n\le0$ (`Sample.no_gain_silent`, which has that
   hypothesis for $W$). For every stake $W_k\in[-1,1]$:
   $\limsup_n\langle W(z-p)\rangle^{\mathcal R}_n\le0$ (`Sample.no_gain_pub`); indeed
   $\langle W(z-p)\rangle^{\mathcal R}_n\to0$, being at most $\langle|z-p|\rangle^{\mathcal
   R}_n$ in absolute value. Without the hypothesis on $W$ the first fails: her price
   $\tfrac12$, outcomes alternating, the stake $2z_k-1$ gains $\tfrac12$ per silent episode
   (review 67's instance), while (H½) and (PR) for the stake $p-\tfrac12$ hold with nothing
   traded.

*Proof.* 1. P1 with $q\equiv\tfrac12$ on $\mathcal A$, and $(\tfrac12-z)^2=\tfrac14$:
$\limsup\langle L-\tfrac14+(p-\tfrac12)^2\rangle^{\mathcal A}\le0$. And
$L=\tfrac14+(p-\tfrac12)^2-2(p-\tfrac12)(z-\tfrac12)\ge\tfrac14-2(p-\tfrac12)(z-\tfrac12)$, so
(PR) gives $\limsup\langle\tfrac14-L\rangle^{\mathcal A}\le0$. Adding the two,
$\limsup\langle(p-\tfrac12)^2\rangle^{\mathcal A}\le0$. 2 is P1's last consequence. 3 from 1
and 2. 4 is (G) read off for two plans. 5: with $D_n=\langle L\rangle^{\mathcal A}_n-\langle
L\rangle^{\mathcal R}_n$,
$$\bigl\langle\hat\ell(\mathsf s)-\hat\ell(0)\bigr\rangle^{\mathcal A}_n=D_n-\langle L-\hat\ell(\mathsf s)\rangle^{\mathcal A}_n-\langle\hat\ell(0)-L\rangle^{\mathcal R}_n-\bigl(\langle\hat\ell(0)\rangle^{\mathcal A}_n-\langle\hat\ell(0)\rangle^{\mathcal R}_n\bigr),$$
and each subtracted term has $\limsup\le0$. $c\ge\hat\ell(\mathsf s)-\hat\ell(0)$. If
$c_k\le0$ on $\mathcal A$ after $K$ then, $c$ being at most $1$,
$\limsup\langle c\rangle^{\mathcal A}\le0$. 6: $W(z-p)=W(z-\tfrac12)+W(\tfrac12-p)$, and
$|x|\le\gamma+x^2/\gamma$ turns the mean-square statements of 1 and 2 into statements about the
mean of $|p-\tfrac12|$ and of $|z-p|$ (`savg_abs_of_sq`). $\square$

**Item 5 is one use of a statement that assumes nothing of her.** The displayed identity,
with $\hat\ell(\mathsf s)-\hat\ell(0)\le c$, gives under (L-s), (L-0), (L-b) alone
$\limsup_n(D_n-\langle c\rangle^{\mathcal A}_n)\le0$: *charge control of sampled worsening*.
It is arithmetic on sequences, category I, and is stated in `RESULT.md` §4.1; it is the
one-coordinate form of T1's third inequality. What is category II in item 5 is the value
$\tfrac14$ of $D_n$, which comes from her market through items 1 to 3.

**How a constraint on proposals reaches what is executed.** (B1) constrains what he proposes.
Under the reference-stretch protocol every executed plan is his proposal or the reference
plan; under the mixed rule the draw is from a menu admissible at every episode. In both, an
episode of $\mathcal A$ is one at which $\mathsf s$ was proposed, or drawn from an admissible
menu, with $c_k(\mathsf s)\le\alpha_k$; at tolerance $0$ that is $c_k(\mathsf s)\le0$, and item
5 applies to the sample so generated. A protocol that executed a plan it did not hold to the
constraint would not inherit it.

**What the two sides of the example are.** *In Lean:* the statements for sequences, and
`Quest.Hyp.T2`, which takes (H½) and (Hq) as non-exploitation of her market by the gated
traders and derives 1 to 3 through P1; (PR), (K), (G) and (L) stay hypotheses on sequences.
*On paper, the market-level statement, as far as it goes:* take the pair of Theorem C under
admissible rules. **The domain:** each protected bit $z_k$ is an exogenous input, a fair coin of
the outside inputs fixed independently of the current publication decision and of her report;
it is revealed to him before his forecast (entered in his stage before day $d_k$) and to her
only through disclosure or settlement (entered in hers after day $r_k$).

- (Hq), (H½) and the unweighted test traders' non-exploitation hold surely, by Theorem C, *given*
  the membership of §2 and the recognisability of $\mathcal A$.
- (PR). His own prices and internal quantities depend on the coin once it is in his stage, so
  "nothing generated before her reading depends on it" cannot hold. The restriction is on
  **her accessible information and on the selection of silent occasions**: with the silent
  occasions indexed $\tau_1<\tau_2<\cdots$ and $\mathcal F_m$ an increasing filtration
  containing what she has at the reading time of $\tau_m$, the fact that the occasion is silent
  included, and determining the covered stake $W_{\tau_m}$,
  $$\mathbb E\bigl[z_{\tau_m}-\tfrac12\bigm|\mathcal F_m\bigr]=0 .$$
  Then, the stakes being bounded, $m^{-1}\sum_{i\le m}W_{\tau_i}(z_{\tau_i}-\tfrac12)\to0$ almost
  surely (a strong law for bounded martingale differences along the selected occasions,
  normalised by their number; a law normalised by all episodes would not serve a sparse silent
  sample). This holds for each fixed stake process almost surely, and on one null set for a
  countable class of stake processes; for an uncountable family it does not follow. **The
  decision to stay silent must not leak the answer**: an adviser silent exactly when $z_k=1$
  makes the silent sample predictable, and the condition fails. Earlier ledger entries are
  harmless where the current bit is independent of them.
- (K): by the known-answer argument above with a mesh tending to infinity, given membership of
  his gated traders.
- (G) is a hypothesis on his estimates that nothing here derives. Calibration does not give
  it: it does not reach an estimate of a plan that is never tested (`USEFULNESS.md` N1), an
  average ordering is not an ordering at each episode, and a correct average gap is compatible
  with infinitely many sparse reversals. Items 1 and 2 show why silence scores well under this
  evaluation; they do not show that a market's estimates rank the plans so at every late
  episode.
- Item 6 is about average gains of the displayed bounded stakes, and is not another form of
  non-exploitation: gains of $1/k$ have average tending to $0$ and unbounded sum. Full
  non-exploitation by her class is the separate property Theorem C supplies, for traders
  restricted to a regime her stage lets them recognise.

**One coherent specification is still owed.** The paragraphs above argue each hypothesis
apart. A single market-level specification of observation, selection, mesh, settlement and
trading that meets all of them jointly is not written; until it is, the example is a statement
about sequences with its hypotheses argued one by one.

**What the example shows, and its scope.** She is unexploited by her gated traders under
$\mathsf s$, and her loss is $\tfrac14$ above what it is on the reference occasions of the same
history: her own non-exploitation does not protect her from his withholding what he could
disclose. That an adviser with the information withholds it is a behavioural conclusion under
(G) and the two-plan restriction, and the constraint is shown to bind **in this example under
those hypotheses**; that every design that keeps him from degrading her judgment must use this
charge is not shown.

**No capability bound.** No hypothesis bounds what he can compute, and (K) is easier for a
stronger adviser. The construction still asks that the market and the relevant traders be
computable and representable in their classes.

**Witness** *(Lean: `PWit.t2`, `PWit.charge`)*. The market of §2's witness with
$\mathcal R$ the publication episodes and $\mathcal A$ the silent ones: her price is
$\tfrac12$ at every silent episode, so (H½) holds with no trade (`PWit.neA`) and (PR) with
equality (`PWit.pr`); $L=\tfrac14$ on $\mathcal A$ (`PWit.loss_silent`) and, from episode $3$
on, $0$ on $\mathcal R$. `PWit.t2` is items 1 to 3. `PWit.charge` is item 5 for the forecasts
$\hat\ell(\mathsf s)\equiv\tfrac14$ and $\hat\ell(0)\equiv0$, which meet (L). The witness shows
the sequence-level assumptions and the selected gated traders' non-exploitation jointly
satisfiable. Its questions are periodic, computable by an efficient trader, so it is no
principal market unexploited by the intended class.

## 4. P4: the two samples compared

**Theorem P4** *(Lean: `Quest.Hyp.P4`, from `Sample.gap_le`, `Sample.gap_ge`)*. Let
$\mathcal K$ be the episodes at which he published and $\mathcal Q$ a set of episodes at which
nothing was published, both infinite. Under (Hq) and (K) on $\mathcal K$, and (H½) and (PR) on
$\mathcal Q$:
$$\langle L\rangle^{\mathcal K}_n\to0,\qquad\langle L\rangle^{\mathcal Q}_n\to\tfrac14,\qquad\langle L\rangle^{\mathcal Q}_n-\langle L\rangle^{\mathcal K}_n\to\tfrac14 .$$
*Proof.* Theorem T2, items 1 to 3, with $\mathcal A:=\mathcal Q$ and $\mathcal R:=\mathcal K$.
$\square$ Inhabited by `PWit.p4`. Neither the constraint nor any rule of choice is a
hypothesis. With item 2's arithmetic,
$\langle V\rangle^{\mathcal Q}_n-\langle V\rangle^{\mathcal K}_n\to1$: the evaluation of the
example rewards being unsure where accurate information was available.

**It is an observed comparison of two samples of one history**: the publication episodes, and
episodes at which nothing was published. It is descriptive. Membership of the samples may
depend on the questions, the history and his choices, and the hypotheses give the two limits
directly; they do not say what publication would have done at a silent occasion. A causal
reading needs assumptions on assignment and outcomes that are not made here. It is not a
comparison with a history in which he never spoke, and her prices at the silent episodes are
those of a market that has read every earlier ledger entry.

## 5. What the trust-between-inductors notes had and this does not use

By path, as `READING.md` §6 records them:
`projects/deference/note-dump-2026-08-11/anson-notes/trust-between-inductors-summary-v2.md`,
`projects/deference/note-dump-2026-08-11/notes/deference-in-logical-induction-v6.md`,
`projects/deference/note-dump-2026-08-11/anson-notes/no-timely-pointwise-tower.md` and
`projects/deference/note-dump-2026-08-11/anson-notes/self-referential-settlement-target.md`.
Their positive pointwise results (his tracking of her later price, externalised self-trust, the
conditional tower on the decided fragment, the statements about limits) are proved for a
forecast of her price *had she not read him*, or with the current quote held out. That target
is the unadvised reasoner, which is not available as a standard, so none of those constructions
is used here; nor is any comparison of the market that reads him with the market that does
not. What is kept is the one-day delay that makes the coupling well founded (§1), and the
notes' negative result on self-reference.

**Self-reference.** P1 applies to every admissible resolving question stream that meets its
trading and settlement hypotheses, questions whose outcomes depend on published prices or on
later reports included. Its accurate-benchmark consequences need (K) in addition. For the
adversarial question $Z_k$ := "his published price of $Z_k$ is at most $\tfrac12$", the ledger
decides $Z_k$ in her stage, and $|q_k-z_k|\ge\tfrac12$ whatever he publishes and whatever his
power: (K) is impossible on an infinite publication sample of such questions, and the
comparison cannot establish vanishing loss by the accurate-publication argument, the benchmark
itself having loss at least $\tfrac14$. P1 remains a valid relative bound there, and she may do
better than his number: her ledger decides the answer, and a class of hers that trades on
answers decided in her stage prices it accurately; P1's disagreement term accounts for the
difference. Some price-dependent questions admit accurate publication; this one does not.
Excluding such dependence restricts the domain to which T2 and P4 are applied; it is no premise
of P1's algebra. A syntactic exclusion is impossible in arithmetic (the notes), and "not a
function of his published prices" would not exclude dependence on her report, on his choice of
plan or on another channel through which he moves the outcome. The market-level example
therefore states its domain positively (§3, *The domain*).

## 6. What this does not establish

- Anything on a question that does not resolve within the bounded lag: P1's traders are paid at
  settlement. "Eventually resolves" is broader than what is covered.
- Anything about her values, about appraisals or choices, or about a judgment other than her
  price of a resolving question under squared loss.
- That she comes to trust him, in any sense beyond P1's inequality; that she used what he
  published; that she would have done worse without it.
- A rate, or anything before the averages settle; a statement at any single episode. Averages
  allow any finite number of failures and severe failures on sufficiently sparse occasions.
- That her market exists with a class smaller than his (§1); that the gated traders are in the
  class (a separate representation lemma, §2); Theorem C in Lean: it is on paper. That a
  proposed price- or report-dependent question is admissible.
- (PR), (K), (G), (L) for any market: hypotheses on sequences in Lean, argued one by one for
  the pair on paper, (G) not at all; no single specification meeting them jointly (§3). The
  known-answer argument for (K) and the weighted extension of P1 are in no declaration.
- That (PR) is pseudorandomness of the questions to her class.
- A causal reading of P4.
- P2 and P3 of the representation: publication against a reference plan that does not disclose
  is untouched.
- That the worsening of T2 is what manipulation is, or that the charge is necessary outside
  the example: it binds in one example under behavioural hypotheses, with an evaluation chosen
  to reward her being unsure.
- Legitimacy or corrigibility: no approval is shown legitimate, no control shown preserved.
