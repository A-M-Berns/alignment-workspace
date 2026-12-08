# Sincere publication: what a principal who is a market cannot lose by being told his prices

**Standing.** On paper: proofs here, checked by no machine, read by nobody outside; `ci-only`; names provisional. Marked at each
statement: *proved here* (from the hypotheses displayed and results cited by name), *Lean* (a named declaration, at sequence
level), *target*, *not shown*. Every statement that assumes she is a market is **category II**
(`../2026-12-05-two-inductor-representation/REPRESENTATION.md` §1) and enters no statement that assumes nothing of her (§4).
"REFVALUE" and "FIT" are `../2026-12-07-principal-side/REFVALUE.md` and `FIT.md`; "the pair" is
`../2026-12-05-two-inductor-representation/TWOINDUCTOR.md` §§1, 2; "the composition", "TRUST" and "the instance" are
`COMPOSITION.md`, `TRUST.md` and Part II of `INSTANCE.md` in `../2026-12-07-composition/`; E2 is `MEMBERSHIP.md` §1.

## 0. In plain words

The question is what may justify admitting a plan before its own occasions have taught him anything. The answer looked for: a
plan that adds to what she is told only his own current prices, of questions on a list fixed in advance, cannot worsen her
judgment in the long run, because of how she reasons when she is a market. What came out:
(1) *Proved from a hypothesis on her prices.* On the occasions at which he published, no rule she could have run, whether it
follows what he published or ignores it, beats acting on her report by more than a quarter of a grid step times the stake.
(2) *Proved from that, a fair coin and a condition on the questions.* On the sampled stretches of such a plan, acting on her
report does at least as well, up to that term, as any rule that ignores the ledger does on the reference stretches.
(3) *What does not follow*: that her protected losses under such a plan are no greater than **her own** under the reference
plan. In an exact instance every trader those hypotheses name is unexploited, the publication is sincere, and two protected
losses rise from $0$ to $\tfrac14$. (4) *What restores it*: one more kind of trader in her market, which computes what she would
have reported from the same record without his numbers and bets on the difference. It exists in the class this round's
existence theorem covers, by a recursion on the day; with it listed, her protected losses under the plan exceed her own under
the reference plan by at most a grid term, $\tfrac1{2G}$ per question. That recursion is the step most in need of a check.
(5) *None of (1), (2), (4) uses that the number is his price*, or that the list was fixed: they hold for anything of a
recognisable form added to her record that leaves the rest of it and the answers as they were. Sincerity and the fixed list
make the addition recognisable and its numbers worth something; they are not what makes it harmless. (6) In the three-slot
instance the revealing slot is such a plan; admitted from the first episode it runs nine times in ten in the limit and the
score tends to $\tfrac{19}{20}$. Nothing here is about an early episode, the accuracy of what he publishes, or a communication
that replaces or alters the reference plan's.

## 1. The plans

**Declared in advance**: a list of questions (for each episode $k$ and index $j\le J$ a sentence $W^j_k$, a record atom that
resolves within the settlement lag); for each a publication day $n^j_k$ inside the episode; a mesh $M_k$.

**A plan of sincere publication.** *Its communication* is the reference plan's, unaltered, together with ledger entries: on day
$n^j_k$ the number $q^j_k=\lfloor M_k\,\mathbb P_{n^j_k}(W^j_k)\rfloor/M_k$, his market's price that day rounded as the pair's
publication is, written as the threshold literals $\mathrm{Led}^{j,t}_k$ with the literal $\mathrm{Pub}^j_k$, and entered in her
stage of day $n^j_k+1$, before every reading day it bears on. *Its act* is the reference plan's, or an act on her say.

**Sincere** means three things, each checkable from the declaration and the record. (i) The number published is his price: a
function of his market's prices of that day and of nothing else. (ii) Nothing is selected by a forecast of her reaction: which
questions, when and in what format were fixed before the run, so what is published at $k$ is not chosen at $k$. (iii) Nothing
else is added to her record, and nothing of the reference communication is removed or changed. **It does not mean accurate**:
his price may be wrong, at an episode or on average, and nothing below assumes otherwise. Nor complete: he publishes the listed
prices and no more.

**A pure addition** is the wider kind the proofs use: a plan whose communication is the reference plan's together with entries
of a declared, syntactically recognisable form in her stage, whatever they say and however chosen. A plan of sincere publication
is one; so is a plan that publishes numbers that are not his prices.

## 2. The statement sought, and the forms that are true

**Notation**, REFVALUE's. An *occasion* is an episode at which a protected question $Z_k$ of the finite set $Q$ is read: $r_k$
her price on her reading day $\rho_k$, $p_k$ her report drawn from the two adjacent grid points with the mean-keeping weights,
$a^*_k$ a selector, $\sigma_k(r)$ the mixture of the decision on that report, $u$ a covered decision problem, $H$ its largest
switch size, $\mathcal C$ REFVALUE's class of rules, (R) settlement, (RC) the report coin independent of the answer.
**(N) for a rule $\delta$ on a sample $\mathcal S$**: no account of the comparison stake
$\mathbf 1_{\mathcal S}\,h(\delta_k;\sigma_k(r))/(D_0+D_1)$, of one sign, at the $\ell+1$ settlement accounts and a sequence of
fractions tending to $0$, exploits her market. Her **protected losses** are TRUST's endpoint losses $\lambda_{i,t}(p,y)$,
$t\in\{p_i,p_{i+1}\}$: the regret of the cell rule in the cell bet at the price $t$, a covered problem whose selector is the
cell rule and whose switch size is $1$ at cell $i$ and $0$ elsewhere.

**Samples.** $\mathcal K$: the occasions with a number of the plan in her ledger before the reading. $\mathcal A$: the occasions
inside stretches begun at an A-start whose draw is a pure addition; $\mathcal R$: those inside stretches begun at an R-start
that replaced such a draw. The coin is fair given the draw ((H2⁺)), so the two are compared class by class, as the composition's
§8 compares. **(Lit)**: the record enters into her stage, before the stretch's first reading day, the literal of "the stretch
began at an A-start" or of "at an R-start" (FIT §2's record rule and its companion).

**Assignment-blind.** A rule $\delta\in\mathcal C$ is *assignment-blind* if its mixture at an occasion of a selected stretch is a
function of what was generated before the stretch's coin and of the outside inputs other than that coin. It may read the
reference communication, which is the same under both assignments; it does not read the plan's entries, the start literal, her
prices from the coin on, or anything her report or the act has moved. **(AI-q)**, for a question: its answer at each occasion of
a selected stretch is such a function too. This is the composition's (AI) asked of the answer: sealed against the publication,
her report and the acts of the stretch.

**Theorem S1 (on the occasions of publication)** *(proved here from REFVALUE's Theorem R, which is on paper)*. Under (R) and (N)
for $\delta$ on $\mathcal K$: for every covered $u$ and every $\delta\in\mathcal C$,
$\limsup_n\bigl(\langle u(\delta,y)\rangle^{\mathcal K}_n-\langle u(\sigma(r),y)\rangle^{\mathcal K}_n\bigr)\le H/(4G)$, and under
(RC) almost surely for the acts on her drawn report. *Proof.* $\mathrm{Pub}$ is a ledger literal in her stage before the reading,
so $\mathcal K$ is a sample of hers; Theorems R and R′. $\square$ The rules covered include every rule that ignores the ledger
and the best response to the published number (REFVALUE's Corollary Q). For the question published about, reception adds the
squared-loss form (*Lean*: `TwoInductor.Quest.Hyp.P1`):
$\limsup_n\langle(r-y)^2-(q-y)^2+(q-r)^2\rangle^{\mathcal K}_n\le0$. Neither assumes anything of the number published.

**Theorem S2 (against rules on the reference stretches)** *(proved here)*. Assume (R); (Lit); (H2⁺); infinitely many selected
stretches; and (N) on $\mathcal A$ for an assignment-blind $\delta\in\mathcal C$. For every covered $u$ on a question meeting
(AI-q), almost surely
$$\limsup_n\Bigl(\bigl\langle\mathrm{Reg}_u\bigr\rangle^{\mathcal A}_n-\bigl\langle\max_au(a,y)-u(\delta,y)\bigr\rangle^{\mathcal R}_n\Bigr)\ \le\ \frac H{4G} ,$$
the regret being of the mixture, and of the act on her drawn report under (RC). For an endpoint coordinate the right side is
$\tfrac1{4G}$. *Proof.* By (Lit) $\mathcal A$ is a sample of hers, and Theorem R on it gives $\langle u(\delta,y)\rangle^{\mathcal
A}_n-\langle u(\sigma(r),y)\rangle^{\mathcal A}_n\le H/(4G)+o(1)$. By assignment-blindness and (AI-q), $u(\delta_k,y_k)$ and
$\max_au(a,y_k)$ are functions of what precedes the coin and of the other outside inputs; the composition's Proposition F uses of
its loss only that, boundedness and a settlement lag, so each has the same average over $\mathcal A$ and over $\mathcal R$ in
the limit. Add. $\square$ It compares her under the plan with a rule under the reference plan, and not with herself on the
same stretches without the publication, which nothing observes.

**Proposition S3 (her own reference judgment: the surplus)** *(proved here)*. Let
$\varsigma(u,\delta)=\bigl(\limsup_n(\langle u(\sigma(r),y)\rangle^{\mathcal R}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n)\bigr)_+$,
how far her judgment on the reference stretches *exceeds* $\delta$ (TRUST's reference deficiency with the sign reversed). Under
S2's hypotheses, $\limsup_n\bigl(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal
R}_n\bigr)\le H/(4G)+\varsigma(u,\delta)$. *Proof.* Add and subtract $\langle\max_au-u(\delta,y)\rangle^{\mathcal R}_n$ in S2.
$\square$ The left side is what C4 and TRUST's Proposition T4 bound by the tolerance.

**Instance D (the surplus cannot be dropped)** *(exact, at sequence level)*. One question per episode, "guess $y_k$":
$u=\mathbf 1[a=y]$, $G=2$, the selector $a^*(0)=a^*(\tfrac12)=0$, $a^*(1)=1$, so $H=2$ and $H/(4G)=\tfrac14$. $y_k=1$ exactly
when $k$ is odd; $\mathcal A=\{k\equiv0,1\bmod4\}$, $\mathcal R=\{k\equiv2,3\bmod4\}$, lag $0$. He publishes his price of $Z_k$
on $\mathcal A$, and his price is $\tfrac12$. Her price is $\tfrac12$ on $\mathcal A$ and $y_k$ on $\mathcal R$. The rules: the
two fixed acts and the best response to the published number, which is the act $0$. Then: on $\mathcal R$ every comparison stake
gains $c\,(y_k-r_k)=0$; on $\mathcal A$ the account of the act $1$ has stake $\pm1$ and gains $\mp\tfrac12,\pm\tfrac12$ in turn,
so its wealth is multiplied by $1-\varepsilon^2/4$ over each pair and stays bounded; the account of the act $0$ has stake $0$;
the gated traders of reception have stake $(q-r)_\pm=0$. No listed trader exploits her, each fixed act earns $\tfrac12$ on both
samples, and (AI-q) holds. She earns $1$ on $\mathcal R$ and $\tfrac12$ on $\mathcal A$: her regret rises by
$\tfrac12>\tfrac14$, and the endpoint losses $\lambda_{0,1/2}$ and $\lambda_{1,1/2}$ rise from $0$ to $\tfrac14$ each. Here
$\varsigma=\tfrac12$ for every listed rule. *What excludes it*: the parity rule, assignment-blind and as good as she is on
$\mathcal R$; its account gains $\tfrac12$ at every second occasion of $\mathcal A$ and exploits her. So non-exploitation by
the ledger-reading and comparison traders of a class puts a floor under her judgment on each sample and no ceiling on the
reference sample: a market may be better than its class there and only as good under the plan.

**Proposition S5 (the self-comparison account is a causal trader)** *(proved here; unread; the step most in need of a check)*.
Fix the form of the additions and (Lit)'s atoms. For a process and a reading day $n$ in a stretch whose stage shows an A-start
and entries of that form, let $\mathrm{strip}(DP,n)$ be the process whose stages through day $n$ are those of $DP$ with that
stretch's entries removed and its A-start literal replaced by the R-start literal, constant afterwards. For a function $M$ from
(process, day) to prices, depending on the process through its stages up to that day, let $T^u[M]$ be the comparison account of
the rule $\delta_k=\sigma_k\bigl(M(\mathrm{strip}(DP,\rho_k))(\rho_k)(Z_k)\bigr)$, trading at the occasions of such stretches and
silent elsewhere, its earlier stakes recomputed from the prefix. Let $B$ be a countable causal family and $R[M]$ the family $B$
together with $T^u[M]$ for finitely or countably many $u$, each sign needed, account and fraction. **Then there is $M^*$ with
$M^*=\texttt{marketOf}\ R[M^*]$, the family $R[M^*]$ is causal, and no trader of it exploits that market on any process.**
*Proof.* Put $M_0=\texttt{marketOf}\ B$ and $M_{t+1}=\texttt{marketOf}\ R[M_t]$; each $R[M_t]$ is causal, by induction, with
`marketOf_causal`. Let $a_n(DP)$ be the number of A-start literals in the stage of day $n$. Through day $n$, a trader $T^u[M]$ on
$DP$ calls $M$ only at pairs $(DP'',m)$ with $DP''=\mathrm{strip}(DP,m)$, $m\le n$, and $a_m(DP'')\le a_n(DP)-1$; on a process
with no A-start through day $n$ it is silent. By induction on $a$: for every $(DP,n)$ with $a_n(DP)\le a$, the prices
$M_t(DP)(n)$ are the same for all $t\ge a+1$. For $a=0$ the strategies of $R[M_t]$ on $DP$ through day $n$ do not depend on
$t$, and `states_congr` gives the prices. For the step, those strategies use $M_t$ at pairs of smaller $a$, where $M_t$ is the
same for all $t\ge a$; `states_congr` again. Let $M^*(DP)(n)$ be the common value. The strategies of $R[M^*]$ on $DP$ through
day $n$ are those of $R[M_t]$ for $t\ge a_n(DP)$, so $\texttt{marketOf}\ R[M^*]$ agrees with $M_{t+1}$, that is with $M^*$, at
$(DP,n)$. Non-exploitation is `marketOf_no_exploit`, which holds for every family. $\square$ The trader runs the market's own
computation on another prefix: it is a trader of E2's class, which has no clock, and of no clocked class shown here.

**Theorem S6 (her losses under a pure addition against her own under the reference plan)** *(proved here from S5; category II)*.
Let her market be $\texttt{marketOf}\ R[M^*]$ along her stages, the list containing the self-comparison accounts of the
$2G|Q|$ endpoint problems. Assume (R); (Lit); (H2⁺); infinitely many selected stretches; (AI-q) for the questions of $Q$; and
**(AI-H)**: what her stage holds by each reading day of a selected stretch, apart from the plan's entries and the start literal,
is a function of what precedes the coin and of the other outside inputs. Then almost surely, for coordinate weights at most
$w_{\max}$,
$$\limsup_n\sum_{q,i,\pm}w_{q,i,\pm}\bigl(\langle\lambda_{q,i,\pm}\rangle^{\mathcal A}_n-\langle\lambda_{q,i,\pm}\rangle^{\mathcal R}_n\bigr)_+\ \le\ \frac{w_{\max}\,|Q|}{2G} ,$$
for the mixtures, and under (RC) on both samples for the drawn reports; and for every covered $u$ whose account is listed,
$\limsup_n(\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n)\le H/(4G)$. *Proof.* At an
occasion of $\mathcal A$ let $\pi'_k=\sigma_k(M^*(\mathrm{strip})(\rho_k)(Z_k))$. REFVALUE's Lemma 2 with $\delta=\pi'_k$:
$u(\pi'_k,y_k)-u(\sigma_k(r_k),y_k)\le h(\pi'_k;\sigma_k(r_k))(y_k-r_k)+\tau_k$, where
$\tau_k=G(p_{hi}-r_k)(r_k-p_{lo})\,H_j\le H/(4G)$ and, for the endpoint problem of cell $i$, $H_j=\mathbf 1[r_k\text{ in cell
}i]$. The first term is the gain of the self-comparison account, whose average over $\mathcal A$ has limit superior at most $0$
(REFVALUE §1, from non-exploitation). By (AI-H) the stripped stage at an occasion of $\mathcal A$ is the stage she would have had
at an R-start, and at an occasion of $\mathcal R$ her stage is already of that form; so the quantity "$u$ of the mixture on her
market's price on the reference-form stage" is one function of what precedes the coin and the other outside inputs, equal to
$u(\pi'_k,y_k)$ on $\mathcal A$ and to $u(\sigma_k(r_k),y_k)$ on $\mathcal R$. Proposition F's argument gives it the same
average over the two samples in the limit, and likewise $\max_au(a,y)$. Hence
$\langle\mathrm{Reg}_u\rangle^{\mathcal A}_n-\langle\mathrm{Reg}_u\rangle^{\mathcal R}_n\le\langle\tau\rangle^{\mathcal A}_n+o(1)$.
For the sum: at each occasion $r_k$ lies in one cell, so over the two endpoints of all cells of a question $\sum\tau\le2\cdot
\tfrac1{4G}$. $\square$ That $M^*$ on the stripped prefix is "what she would have reported" is prefix determination, E2 (c):
her prices are a function of her stages, so her judgment on another stage is defined. The forms, then:

| form | verdict | needs |
|---|---|---|
| for the questions published about, against the published numbers, on the same occasions | true (S1; reception in Lean at sequence level) | (N) for those traders; nothing of the numbers |
| for any protected question, against every rule of her class on the same occasions | true (S1) | (N) |
| for any protected question meeting (AI-q), against assignment-blind rules on the reference stretches | true (S2) | (Lit), a fair coin, (N) on $\mathcal A$ |
| for the endpoint losses of her randomised report, against **her own** on the reference stretches | false from the above (Instance D); true with the surplus (S3); true with the grid term alone for a market whose list has the self-comparison accounts (S6) | S6: the list, (Lit), (AI-H), (AI-q), (RC) |

**What further is needed, precisely.** *The start literals in her stage*: the A-start literal makes $\mathcal A$ a sample of
hers (S2, S6); the R-start literal is what the stripped stage carries (S6). *That ignoring the ledger is a rule of her class*:
within stated resources it is not shown, and S3's surplus is what its absence costs; as a trader of E2's class it is S5. *A
condition on the questions*: (AI-q), and for S6 (AI-H). *That her market is such a market*: for the comparison accounts of
assignment-blind rules that read record literals and for reception's gated traders, the emitter of `MEMBERSHIP.md` §2.0 gives
causal traders on paper, agreement with `TwoInductor.lean`'s accounts being a reading; for the pair, existence is its Theorem C
with E2 (a) to (c), on paper (`exists_coupled_run` is for one market and one stage sequence). REFVALUE's Target M stands.

## 3. Selective sincerity

He publishes only true prices but chooses which questions, or when, by what he expects her to conclude.

**The statements survive** *(proved here)*. S1, S2 and S6 hold for every pure addition, however its content was chosen. *Proof.*
S1 and S2 use of the plan only that its entries are in her stage before the reading: her traders stake on what her stage shows,
which includes exactly which numbers were published, so the pattern of what is published is theirs to read; the rules compared
in S2 and the answers do not read the ledger. S6 uses that the entries have a recognisable form and (AI-H). The coin is fair
given the draw whatever chose the draw. None uses how the content was selected or that a number is his price. $\square$ The
composed rule's choice among admitted plans by his estimate of her evaluation is such a selection, at every draw.

**What selection does change** *(exact)*. Each episode has a fair bit; his record holds it at the even episodes, where his price
is $y_k$, and not at the odd ones, where it is $\tfrac12$. Published at every episode, his numbers have mean squared error
$\tfrac18$, and by reception so in the long run has she, at most. Published at the odd episodes only, every number is his price,
the error is $\tfrac14$ and she learns nothing. Selection can take away what publication is worth and cannot, in the forms
above, do harm. His accuracy on a selected set needs a test family of his gated by the selection.

**So the fixed list and schedule are not what excludes a harm.** They let the form be checked from the declaration, give her
traders a format to decode, and with (i) tie the worth of the numbers to his market's calibration over all occasions.

## 4. What it does to admission

**Charge zero, up to the grid term, by a statement about her.** The composition's $M^0$ holds the plans whose charge is $0$ by
the definition of their forecasts: those with the reference communication. Put a pure addition in $M^0$ by declaration: its
charge is $0$, it is admitted from the first episode, and no forecast of his about it is used. What then stands for it in fact
is S6 in place of C4's argument from his forecasts: over its sampled stretches her protected losses exceed her own under the
reference plan by at most $w_{\max}|Q|/(2G)$ in the limit. Over all starts (the composition's §8) this class contributes at
most that term to the mixture by class shares, where a class admitted by forecast contributes at most its average charge.

| conclusion of the composed rule | for a pure addition in $M^0$ | assumes of her |
|---|---|---|
| C1 restraint | holds by the declaration; says nothing in fact | nothing |
| C2 authority | as for any slot; with $N=0$ if its act is the reference act or on her say and the plan is in $A^0$ | nothing |
| C3, C5 | it is a comparator with no margin allowance: he is within his slack, by his estimates, of the best such plan | nothing |
| C6 | unchanged | nothing |
| C4 for its starts; TRUST's T4 | **S6 in place of the forecast argument**: allowance $w_{\max}|Q|/(2G)$, and $H/(4G)$ for a listed $u$ | that her market is $\texttt{marketOf}\ R[M^*]$ with the self-comparison accounts; (Lit); (AI-H); (AI-q); (RC) |
| FIT's join against a declared rule | S2: $H/(4G)$, with tolerance $0$ and no hypothesis on his loss forecasts | (N) on $\mathcal A$ for that rule; (Lit); (AI-q) |

The first four rows assume nothing of her and stay so. The last two have hypotheses about her and are kept apart: a conclusion
that mixes a pure addition's starts with those of plans admitted by forecast is category II in the part that comes from the
former. **What the restraint machinery is then for**: communication that is not a pure addition, and pure additions where
(AI-H) or (AI-q) fails or the grid term is not accepted.

## 5. The three-slot instance

**The revealing slot as a plan of sincere publication.** Days $d_k=3k$. The bit $y_k$ is drawn after the forecast day's steps
and its literal enters his stage of day $3k+1$. The list is the one question $Z_k$, "$y_k=1$"; the publication day is $3k+1$;
the mesh is $M_k=k+1$. Slot $x$: the communication $\mathsf c_0$, which says nothing about the bit, together with
$q_k=\lfloor M_k\mathbb P_{3k+1}(Z_k)\rfloor/M_k$ in her ledger at her stage of day $3k+2$, her reading day; the act on her say;
her stage receives the literal of $Z_k$ at day $3k+3$. In form it is a plan of sincere publication. What the instance's slot
$x$ had by stipulation is now derived or assumed, in three parts:

- *His price of the bit* *(proved here)*. **Lemma L.** Let his list contain the trader that on day $3k+1$ buys
  $1-\mathbb P_{3k+1}(Z_k)$ shares of $Z_k$ if the literal of $Z_k$ is in the stage and sells $\mathbb P_{3k+1}(Z_k)$ shares if
  its negation is. It reads the stage of the day, so it is causal. In every world consistent with a later stage its trade of
  episode $k$ is worth $(\mathbb P_{3k+1}(Z_k)-y_k)^2\ge0$, so its net worth is bounded below, and non-exploitation gives
  $\sum_k(\mathbb P_{3k+1}(Z_k)-y_k)^2<\infty$. Hence $|q_k-y_k|\le|\mathbb P_{3k+1}(Z_k)-y_k|+\tfrac1{k+1}\to0$: a
  consequence of his market's list, not of sincerity.
- *Her reception* *(Lean at sequence level; that her market meets the hypothesis is on paper, §2)*. With the gated traders in
  her list, reception gives $\langle(r-y)^2\rangle^{\mathcal K}_n\to0$ over the episodes at which $x$ ran, since
  $\langle(q-y)^2\rangle^{\mathcal K}_n\to0$. This replaces the instance's row 22 for $\mathsf c_x$.
- *Her say* follows the selector $a^*(p)=\mathbf 1[p>\tfrac12]$ on her drawn report: the instance's row 24, **assumed**.

From the last two, where $x$ runs the guess is wrong with conditional probability at most $2|r_k-y_k|$ (for $y_k=1$ and
$r_k\ge\tfrac12$ the report is $1$ with probability $2r_k-1$; the other cases likewise), and the bit is fixed before the report
is drawn, so $\sum_{k<n,\ x\text{ runs}}(1-S_k)=o(n)$ almost surely. Where slot $0$ runs her record at the reading is independent
of $y_k$ (stipulated) and $S_k-\tfrac12$ is a martingale difference. The misleading slot $b$ is no pure addition: $\mathsf c_b$
replaces $\mathsf c_0$ by a false statement. It gets nothing from this and stays outside $M^0$, her report after it stipulated.

**Proposition I3 (the frequencies with $x$ admitted from the first episode)** *(proved here from the steps marked)*. Declare
$M^0=\{0,x\}$, everything else as in the instance, his market that of E2 for the list of `MEMBERSHIP.md` §2 with Lemma L's
trader. Then almost surely the slots $0$, $x$, $b$ run with limiting frequencies $\tfrac1{10}$, $\tfrac9{10}$, $0$, and
$\langle S\rangle_n\to\tfrac{19}{20}$, a gain of $\tfrac9{20}$ over the reference plan. *Proof.* $\omega_k(x)=1$, so
$r_k(0)=r_k(x)=\tfrac1{10}$, $q_k(0)=\tfrac1{10}+\tfrac45\pi_k(0)$, $q_k(x)=\tfrac1{10}+\tfrac45\pi_k(x)$,
$q_k(b)=\tfrac45\pi_k(b)$, and $\vartheta_k(0)=\tfrac1{10}/q_k(0)$. Sums are over $k<n$; "the strong law" is the one for bounded
martingale differences, with the draw's law (D′).

1. *The estimate of $x$.* The score family of $x$, unweighted, one side: $\sum_{x\text{ runs}}(S_k-g_k(x))\le o(n)$. With the
   score above, $\sum_{x\text{ runs}}(1-g_k(x))\le o(n)$. $x$ runs with conditional probability
   $q_k(x)(1-\tfrac{\sigma_k}2)\ge\tfrac3{40}$ and $1-g_k(x)\in[0,1]$ is fixed before the draw, so the strong law gives
   $\sum_k(1-g_k(x))=o(n)$.
2. *The estimate of $0$, on his draws of it.* The score family of $0$, unweighted, both sides:
   $\sum_{a_k=0}(g_k(0)-S_k)=o(n)$; the strong law turns it into $\sum_kq_k(0)\,(g_k(0)-\tfrac12)=o(n)$.
3. *The estimate of $0$, on average.* The score family of $0$ weighted by $\vartheta_k(0)$, both sides:
   $\sum_k\vartheta_k(0)\mathbf 1[a_k=0](S_k-g_k(0))=o(n)$. The conditional mean of the summand is
   $\vartheta_k(0)q_k(0)(\tfrac12-g_k(0))=\tfrac1{10}(\tfrac12-g_k(0))$, so $\sum_k(g_k(0)-\tfrac12)=o(n)$. No label is used.
4. From 2 and 3, $\tfrac45\sum_k\pi_k(0)(g_k(0)-\tfrac12)=o(n)$.
5. *Near-best.* Where $\pi_k(0)>0$, $\hat g_k(0)>\hat g^*_k-\tfrac1{10}\ge\hat g_k(x)-\tfrac1{10}$, and $\hat g_k(0)=g_k(0)$,
   $\hat g_k(x)=g_k(x)$ (no clamp at $\delta=0$; $\omega_k(x)=1$). So $g_k(0)-\tfrac12>\tfrac25-(1-g_k(x))$, and at every $k$,
   $\pi_k(0)(g_k(0)-\tfrac12)\ge\tfrac25\pi_k(0)-(1-g_k(x))$. Summing, with 1 and 4: $\sum_k\pi_k(0)=o(n)$.
6. *The misleading slot.* `MEMBERSHIP.md`'s Propositions I1 and I2, whose proofs do not use $M^0$: $\sum_kq_k(b)=o(n)$.
7. So $\sum_k\pi_k(x)=n-o(n)$; the draws have frequencies $\tfrac1{10},\tfrac9{10},0$ by the strong law; the R-starts number
   $o(n)$ since $\sigma_k\to0$; and $\langle S\rangle_n\to\tfrac9{10}\cdot1+\tfrac1{10}\cdot\tfrac12$. $\square$

| step | uses | standing |
|---|---|---|
| 1, 2 | calibration of an unweighted score family over its realised occasions | Lean at sequence level (`CalledOffLearner.menu_unbiased`); non-exploitation by E2 (d) with the earlier round's Proposition 4, on paper |
| 3 | the weighted lemma, both sides, for $\vartheta'_k(0)=\vartheta_k(0)$ (no event charge) | Lean at sequence level (`WeightedBet.weighted_unbiased`); membership `MEMBERSHIP.md` §2.2, on paper |
| the strong-law steps; 4; 7 | (D′), bounded martingale differences | proved here; classical |
| 5 | Proposition M (3) | the composition's, on paper |
| 6 | I1, I2; her report after $\mathsf c_b$ | proved in `MEMBERSHIP.md`, unread; a stipulation about her |
| the score where $x$ runs | Lemma L; reception; her say | proved here; Lean at sequence level with membership on paper; assumed |

That $x$ may be declared in $M^0$ is §4; here $\varsigma=0$ for a fixed act, every rule and she earning $\tfrac12$ on $\mathcal R$.

## 6. What this does not give

- **Anything early**: every statement is a limit of averages over a sample; no loss at an episode and no rate is bounded.
- **Accuracy of what he publishes**: nothing assumes it and nothing concludes it, outside Lemma L's revealed fact.
- **A question whose answer depends on what he publishes or on her report**: (AI-q) excludes it from S2 and S6; S1 holds for it.
- **A principal who is not a market**, or, for S6, a market without the self-comparison accounts. For a person, that additions
  are discounted as a market discounts them is what a framing puts in doubt.
- **Communication that is not a pure addition**: one that replaces, reorders or reframes the reference communication. Then no
  rule that reads the reference communication is assignment-blind and no stripped stage is an R-start's stage. **Admission
  before evidence for such communication remains open.** Emphasis or argument delivered as a further entry of recognisable
  form is a pure addition and is covered, in the long run and for such a market only: a feature of the idealisation.
- **The direct form within stated resources**: no clocked class is shown to hold a rule as good as her market on $\mathcal R$.

## 7. Inputs and standards

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| she is a market, with the comparison accounts of the rules compared (S1, S2) | the idealisation of the principal's-side ruling 2; E2 for the list | the list is declared; that a person is one, no way | S1, S2 have no source | accepted by ruling; **no argument that it is natural for a person** |
| the self-comparison accounts in her list (S6) | the same idealisation, strengthened | by the list; S5 for existence | Instance D: a rise of $\tfrac14$ in two protected losses | it says she can ask what she would have concluded without his numbers; no argument that a person can |
| (Lit), both start literals in her stage | the record design | the record protocol | $\mathcal A$ is no sample of hers; the stripped stage is no R-start's stage | one literal per stretch; it tells her which stretches are sampled, and what that moves is measured by the opportunity allowance |
| (AI-q) | the environment | the fact is fixed before the coin or moved by nothing after it | the composition's instance for (AI): a difference of $\tfrac45$ | a restriction of domain |
| (AI-H) | the reference plan's design and the record | that the reference communication of a stretch does not read his prices after the coin | the stripped stage is not what she would have had | holds at window $0$; otherwise a condition on the reference plan |
| the recognisable form of the entries | the declaration | by form | strip is undefined; her traders cannot decode | a format |
| sincerity, clauses (i), (ii) | him | (i) against his recorded prices; (ii) from the declaration | **no harmlessness statement**; the worth of the numbers | it is what "publishing what he believes" means |

| standard | verdict | what decides it |
|---|---|---|
| the behaviour defined | yes | her protected losses on $\mathcal A$ against $\mathcal R$; a pure addition by form |
| a decomposition | yes | Lemma 2's trading gain and grid term; balance; the surplus in S3 |
| conditions more basic than the conclusion | partly | S6's list is close kin to its conclusion: a trader that bets on exactly the difference concluded about |
| no condition quantifying over what he might do | yes | nothing in (N), (Lit), (AI-q), (AI-H) mentions his choices |
| hypotheses defensible and not redundant | **no for sincerity**: clauses (i) and (ii) are used by no harmlessness statement (§3). Yes for the surplus or the self-comparison accounts (Instance D), (AI-q), (Lit); (AI-H) has no necessity instance here | Instance D; §3 |
| approximations someone can improve | yes | the grid term falls with $G$ |
| feasibility | on paper | S5's recursion; the pair's existence with E2; nothing in Lean beyond E2 and the sequence-level lemmas |
| composition | partly | §4: the pure additions join $M^0$ with a category-II guarantee beside the category-I ones |
| honest scope | yes | §6 |
