# The principal weaker than the adviser by class

**Standing.** A design note on paper, with targets. *Proved here*: the proof is on this page, from the hypotheses
displayed and from statements of `../2026-12-05-two-inductor-representation/` cited by name (`TWOINDUCTOR.md` is
"the pair document", `EXISTENCE.md` "the existence document"; their proofs are on paper unless a Lean name is
given, and a Lean name is a declaration of `lean/Workspace/Deference/Contrib/TwoInductor.lean`). *Target, not
proved*: a statement to be proved. Nothing here is in Lean. Outside review 69 read the first
version (`REVIEWS.md`); nobody outside has read this one. **Every statement about
her market is category II** (the pair document's standing): it assumes she is a market. Comparisons are between
samples of occasions of one history, or with the reference plan. Exact numbers were recomputed in rational
arithmetic by a script kept outside the repository. Provenance `ci-only`. All names are provisional.

## 0. In plain words

Her market is built to be unexploited by a class of traders $\mathcal C_H$; his by a larger class $\mathcal C_A$.
The two may read the same record: what he has and she lacks is traders. The pair exists as before (§1). What she
receives from his published numbers is unchanged, provided her class contains the traders that read the ledger and
bet her price toward it; it need contain nothing that could have computed those numbers (§2). There are streams of
questions, decided by the common record, that a trader of his class forecasts and none of hers does (§3). On such
a stream her own non-exploitation shows her nothing wrong when he stays silent; forecast restraint relative to the
reference plan bounds what silence costs her, by conditions on his forecasts that she can neither see nor test
(§4). What cannot be had: reception without the ledger-reading traders, a bound on worsening from hypotheses on
her class alone, and accuracy on questions about her own report (§5).

## 1. The pair with two classes

**Enumerations.** An *enumeration* $\mathfrak E$ is a computable sequence of pairs (oracle machine, clock), each
clock a total computable function; $\mathcal C(\mathfrak E)$ is the class of causal record-aware traders it
defines by the existence document's (D2) and (C). That document's $\mathcal C$ is the case of all machines with
the clocks $n^c+c$. **She is weaker by class** when her market is $\Lambda_H:=\Lambda_{\mathfrak E_H}$ of
Proposition W1, his is $\Lambda_A:=\Lambda_{\mathfrak E_A}$, and $\mathcal C_H:=\mathcal C(\mathfrak
E_H)\subsetneq\mathcal C_A:=\mathcal C(\mathfrak E_A)$: for instance $\mathfrak E_H$ the machines with clocks of
degree at most a fixed $c_H$, or $\mathfrak E_A$ with a family of clocks larger than the polynomials.

**Proposition W1 (existence for any enumeration, and the pair)** *(proved here, from the existence document's §3
as written)*. (a) For every enumeration $\mathfrak E$ there is a total computable $\Lambda_{\mathfrak E}$ from
finite stage prefixes to belief states such that, along every infinite stage sequence, no trader of
$\mathcal C(\mathfrak E)$ realised along it exploits its prices. (b) For generation rules of the pair that are
total and causal in the order of the pair document's §1, with $\mathbb P_n=\Lambda_A(D^A_{\le n})$ and
$\mathbb H_n=\Lambda_H(D^H_{\le n})$, and every realisation of the outside inputs: the run is unique, both
sequences are stage sequences, no trader of $\mathcal C_A$ exploits $\mathbb P$ relative to $D^A$ and none of
$\mathcal C_H$ exploits $\mathbb H$ relative to $D^H$. *Proof.* (a) The proof of Theorem E1′ (a) uses of the
enumeration: that each index, on each finite observation, yields one validated $n$-strategy (the clock and the
fallback); that index $k$ enters the firm on day $k$ with weights $2^{-k-b}$; Lemma B, Lemma P and the bound (N),
in which the enumeration does not occur; and, for the search to be computable, that the day's strategies come
from simulating finitely many clocked machines on the finite observation, which needs each clock computable. The
polynomial form of the clocks is used only in its §5, for membership. (b) The induction of the pair document's
Theorem C, each market computed from its own prefix by its own function; then (a) for each. $\square$

**What W1 does not say.** That some trader of $\mathcal C_A$ exploits $\Lambda_H$: a smaller enumeration is a
weaker guarantee about her, and that it is a weaker market is §3. The reading of that proof is this note's.

## 2. What survives

| statement of the earlier round | with $\mathcal C_H\subsetneq\mathcal C_A$ | what it asks of $\mathcal C_H$ |
|---|---|---|
| Theorem C, the pair | W1 (b) | a computable enumeration |
| P1, reception (`Quest.Hyp.P1`) | holds as stated: its hypothesis is non-exploitation of her market by the gated traders, and it assumes nothing about the source of the published numbers | the gated traders, both signs, every settlement account, stake fractions tending to $0$: decoding $M_k$ threshold literals and the account's wealth expression within a clock of $\mathfrak E_H$ |
| P1's consequence under (K): her loss on the publication sample tends to $0$ | holds; (K) is about his published numbers, and may rest on his class in place of his access (§3) | the mesh she can decode: (K) wants $\langle M^{-2}\rangle\to0$ on the sample, her clocks want $M_k$ within their bound at the reading day |
| T2 items 1 to 3, P4 (`Quest.Hyp.T2`, `Quest.Hyp.P4`) | hold: sequence-level statements in which neither class occurs | the traders gated on the constant $\tfrac12$, and the silent occasions decidable from her stage |
| (PR), report-orthogonality | a hypothesis as before; it can hold on questions the common record decides (§3) | nothing: it is a condition on her price |
| T2 item 5 (`Sample.charge_ge`, `Sample.excluded`); charge control; T1; the listed-event bound; usefulness on samples | unchanged: they assume nothing of her | nothing |
| the known-answer argument for (K); T2 item 4's (G) | unchanged, the answer computed from his stage by a trader of $\mathcal C_A$; (G) a hypothesis on his estimates | nothing |

**Target W2 (membership at her clocks)** *(target, not proved)*. For $\mathfrak E_H$ with clocks of degree at most
$c_H$, forecast days $d_k=3k$, lag $\ell$ and mesh $M_k\le k+1$: the gated traders of the pair document's §2 are
in $\mathcal C_H$ for an explicit $c_H$. The existence document's Proposition 4 gives membership in the class of
all polynomial clocks for its three families; the gated traders and a bound on the degree are checked nowhere.

**What reading his published record reaches.** P1 holds for any bounded rational stream in her ledger; his loss
forecasts, score estimates and charges are not in it. Were one published, P1 would bound her error on that
question by the published number's and would not test the number's calibration, a property of his market.

## 3. A separation that access does not explain

**Instance S (the alternating stream): a separation for a class declared small** *(proved here; exact)*. Episodes $k\ge0$, lag $0$, $z_k=1$ exactly when
$k$ is even, each $z_k$ entered in both stages on the same day after her reading day: **the record is common**.
Her class $\mathcal C_S$: the *flat traders* (for rationals $c\in[-1,1]$ and $\varepsilon\in(0,\tfrac16]$, buy
$\varepsilon wc$ shares of $Z_k$ at every episode, $w$ the settled wealth), the gated traders of the pair
document's §2, and those gated on the constant $\tfrac12$. His class adds the *parity trader*, which reads
$z_{k-1}$ from the common record and buys $\varepsilon w(1-2z_{k-1})$ shares of $Z_k$. He publishes $q_k=z_k$ at
the episodes with $k\bmod4\in\{0,1\}$ (the sample $\mathcal K$) and is silent at the others ($\mathcal Q$). Her
market prices $Z_k$ at $z_k$ on $\mathcal K$ and at $\tfrac12$ on $\mathcal Q$.

1. *No trader of $\mathcal C_S$ exploits her market.* The gated traders have stake $0$ at every episode
   ($p_k=q_k$ on $\mathcal K$, $p_k=\tfrac12$ on $\mathcal Q$). A flat trader gains $0$ on $\mathcal K$ and, per
   unit, $+\tfrac c2$ and $-\tfrac c2$ at the two episodes of each silent pair: its wealth is multiplied by
   $1-\varepsilon^2c^2/4$ per pair and never exceeds $1+\tfrac{\varepsilon|c|}2\le\tfrac{13}{12}$.
2. *A trader of his class does.* On $\mathcal Q$ the parity trader gains $\tfrac12$ per unit at every episode and
   on $\mathcal K$ nothing: wealth $(1+\tfrac\varepsilon2)^{|\mathcal Q\cap[0,n)|}$, bounded below and unbounded.
3. *The losses.* $L_k=\tfrac14$ on $\mathcal Q$, $L_k=0$ on $\mathcal K$:
   $\langle L\rangle^{\mathcal Q}_n-\langle L\rangle^{\mathcal K}_n=\tfrac14$. A market of his pricing $Z_k$ at
   $z_k$ has loss $0$ at every episode.
4. *The hypotheses of P1, T2 (1 to 3) and P4 hold*, (PR) with equality, and so do their conclusions. With his
   forecasts of her loss $\hat\ell_k(\mathsf s)=\tfrac14$ under silence and $\hat\ell_k(0)=0$ under publication at
   every episode, the forecast conditions (L-s), (L-0), (L-b) hold with equality ($\mathcal A=\mathcal Q$,
   $\mathcal R=\mathcal K$) and the charge of silence is $\tfrac14$ at every episode: T2, item 5.

The pair document's quarter of worsening under silence is reproduced with no entry in his stage that is not in
hers. The class is small by declaration and the market is specified, not constructed as $\Lambda_H$. **Inclusion
of classes orders guarantees and not abilities**: a market built against the smaller class is promised less, and
nothing says it prices worse; here the weakness is put in with the class.

**The report-diagonal stream.** For a pair of W1, the record rule assigns $z_k:=\mathbf 1\{p_k<\tfrac12\}$ after
her reading day $r_k$, on a fresh atom, entered in both stages on one later day within the lag. The rule is
causal and each stage stays consistent; the answer depends on her report (the pair document's *semantic
dependence*). (Cl): if a machine computes a bit $\zeta_k$ from her stages through day $r_k$ within a clock of
$\mathfrak E_H$, the gated traders with the constant $\zeta_k$ are in $\mathcal C_H$.

**Proposition D** *(proved here, (e) excepted)*. On a report-diagonal stream:

- (a) $L_k=(p_k-z_k)^2\ge\tfrac14$ at every episode, whatever her class, his class and his plan.
- (b) If the traders gated on the constant $\tfrac12$ are in $\mathcal C_H$, then $\sum_k|p_k-\tfrac12|<\infty$.
- (c) Under (b)'s hypothesis and P1's, on an infinite publication sample
  $\limsup_n\langle(2q-1)(z-\tfrac12)\rangle^{\mathcal K}_n\le0$ and
  $\liminf_n\langle(q-z)^2\rangle^{\mathcal K}_n\ge\tfrac14$: no plan of his publishes accurately on it.
- (d) Under (Cl), no machine computes $z_k$ from her stages through day $r_k$ within a clock of $\mathfrak E_H$.
- (e) *(target, not proved)* (Sim): a machine computes $z_k$ from the common stages through day $d_k$ within a
  clock of $\mathfrak E_A$, and the gated traders with that constant are in $\mathcal C_A$. Then
  $\sum_k(z_k-\mathbb P_{d_k}(Z_k))^2<\infty$ by the pair document's known-answer argument, and the same traders
  run on her market exploit it. Forecasting the silent run is not publishing accurately in the run with
  publication: (Sim) is for episodes at which he is silent, and a published number changes her report and with
  it $z_k$, where (c) holds.

*Proof.* (a) $p<\tfrac12$ gives $z=1$ and $(1-p)^2>\tfrac14$; $p\ge\tfrac12$ gives $z=0$ and $p^2\ge\tfrac14$.
(b) The trader of sign $+$ buys $(\tfrac12-p_k)_+$ per unit and gains $(\tfrac12-p_k)_+(1-p_k)$; that of sign $-$
sells $(p_k-\tfrac12)_+$ and gains $(p_k-\tfrac12)_+\,p_k$. Both are non-negative and their sum is at least
$\tfrac12|p_k-\tfrac12|$. An account with non-negative gains $g_k$ has wealth $\prod(1+\varepsilon
g_k)\ge1+\varepsilon\sum g_k$; not exploiting, it is bounded above. Sum over the signs and the $\ell+1$ accounts.
(c) For binary $z$, $\tfrac14-(q-z)^2+(q-\tfrac12)^2=(2q-1)(z-\tfrac12)$. P1's quantity differs from the left
side by at most $4|p_k-\tfrac12|$, summable by (b); P1 gives the first claim, and
$(q-z)^2\ge\tfrac14-(2q-1)(z-\tfrac12)$ the second. (d) Such traders would gain $(z_k-p_k)^2\ge\tfrac14$ per unit
at every episode of their account, with no loss: they would exploit $\Lambda_H$, against W1. $\square$

**What D says of the gap.** By (d), forecasting the stream from the record she has takes resources outside
$\mathcal C_H$, and by (a) her market does not do it: where (Sim) holds, what separates the two is their classes
and nothing in the record. (Sim) asks what is written nowhere: her stages through $r_k$ determined by the common
stages through $d_k$ (no outside input between, and he silent at $k$); a time bound for $\Lambda_H$ along the
run, below a clock of $\mathfrak E_A$; membership. A separation of polynomial-degree classes on a stream that
does not depend on her report is not addressed.

## 4. What forecast restraint and trust preservation give her

Forecast restraint relative to the reference plan is the invariant of the composed rule (`COMPOSITION.md`): every
plan that runs has forecast charge at most the tolerance, $c_k\le\alpha_k$. It assumes nothing of her.
**Corollary W3 (within the tolerance of what he knows)** *(proved here, at sequence level)*. *Hypotheses:* the
sample $\mathcal R$ of reference occasions publishes, with P1's hypotheses and (K) on it; on the sample
$\mathcal A$ of his plan's occasions $c_k\le\alpha_k$, with $\limsup_n\langle\alpha\rangle^{\mathcal A}_n\le\bar
\alpha$; the forecast conditions (L-s), (L-0), (L-b) of the pair document's §3; both samples infinite.
*Conclusion:* $\limsup_n\langle L\rangle^{\mathcal A}_n\le\bar\alpha$; and for every decision problem on the
question with finitely many acts, $B=\max_a|u(a,1)-u(a,0)|$, the average over $\mathcal A$ of the regret of
best-responding to $p_k$, against the best act for $z_k$, has limit superior at most $2B\sqrt{\bar\alpha}$, and
over $\mathcal R$ it tends to $0$. *Proof.* Charge control of sampled worsening (the earlier round's `RESULT.md`
§4.1) gives $\limsup_n(\langle L\rangle^{\mathcal A}_n-\langle L\rangle^{\mathcal R}_n-\langle c\rangle^{\mathcal
A}_n)\le0$; P1 with (K) gives $\langle L\rangle^{\mathcal R}_n\to0$. With $a_p$ a best response to $p$ and $a^*$
a best act for $z$: an act's expected payoff at $p$ differs from its payoff at $z$ by $(p-z)(u(a,1)-u(a,0))$, so
$u(a^*,z)-u(a_p,z)\le2B|p-z|$; and $\langle|p-z|\rangle\le\sqrt{\langle L\rangle}$. $\square$

**What her class contributes, and what it cannot check.** It contributes reception on $\mathcal R$ and nothing on
$\mathcal A$. On Instance S with a reference plan that publishes, a silent plan has sampled worsening $\tfrac14$,
so with $\bar\alpha<\tfrac14$ no infinite sample of it meets W3's hypotheses (the pair document's T2, item 5): she
is kept within $\bar\alpha$ of his accuracy on questions no trader of hers forecasts. Not available to any trader
of $\mathcal C_H$: his loss forecasts and charges, unpublished; their calibration, which is non-exploitation of
his market by test traders of $\mathcal C_A$ conditioned on the start events; balance, which is the coin's.
Available to her in arrears, where the start labels are in her stage: the two sample means of her own recorded
losses, which are the conclusion and not the invariant.

**Trust preservation** is the target theorem of `TRUST.md`: whatever her judgment under the reference plan loses
against a rule of a declared class, her judgment under his plan loses at most the tolerance scaled by the stakes
more, for covered decisions on questions that resolve, on average over sampled stretches. It would give her W3's
conclusion for a reference plan under which her loss need not vanish, every covered finite decision problem
controlled through the protected endpoint losses. W3 is the case in which one proper loss suffices, a squared
loss that tends to $0$ controlling every decision problem; `TRUST.md`'s necessity instance is why one does not
suffice in general. **Its hypothesis about her is not derived from her self-trust.** Non-exploitation of her
market by her own class is a statement in her prices; the value of her judgment in frequency against a class of
rules ((V^R), `TRUST.md` §2) does not follow from it by anything here, and that derivation is withdrawn. Two
routes to (V^R) are targets.

- **Target W4a (accurate publication)** *(target; its sequence-level step is W3)*. Where the reference plan
  publishes, reception with accuracy gives vanishing regret: P1 with (K) gives $\langle L\rangle^{\mathcal
  R}_n\to0$, hence regret tending to $0$ for every decision problem on the question, which is (V^R) against every
  rule. Missing for the pair: P1's hypotheses at her clocks (Target W2).
- **Target W4b (class-relative)** *(target, not proved)*. For a declared class $\mathcal D$ of rules: traders of
  $\mathcal C_H$ that turn a rule's persistent decision advantage over best-responding to her price into
  exploitation of her market; (V^R) then holds for $\mathcal C=\mathcal D$. No such family of traders is defined.

**Target W4 (the principal weaker by class)** *(target, not proved)*: for the pair of W1 (b), `TRUST.md`'s Target
TP with (V^R) by W4a or W4b, its allowance $\kappa_q(u)\,\bar\alpha+\varepsilon_R(u,\delta)$ **independent of the
gap between the classes**: $\mathcal C_A$ enters through the calibration of his forecasts and nowhere in the
allowance.

## 5. What cannot be had

**N1 (reception needs the comparison traders)** *(proved here; exact)*. The stream of Instance S, $q_k=z_k$
published at every episode, her class the flat traders alone, her market at $\tfrac12$ throughout. No flat
trader exploits it (§3, item 1). At every episode P1's quantity is
$(p-z)^2-(q-z)^2+(q-p)^2=\tfrac14-0+\tfrac14=\tfrac12$: P1's conclusion fails by $\tfrac12$ with the truth in her
ledger. The gated trader, absent from her class, gains $(q-p)(z-p)=\tfrac14$ per unit per episode.

**N2 (no bound on worsening from her class alone)** *(proved here; exact)*. Instance S as it stands, its two
samples of one history: no trader of $\mathcal C_S$, ledger readers included, exploits her market (§3, item 1),
and her loss is $\tfrac14$ at every episode of $\mathcal Q$ against $0$ at every episode of $\mathcal K$. So no
statement whose hypotheses are non-exploitation of her market by her own class bounds her sampled worsening
against the reference plan below $\tfrac14$, the record being common; W3's bound comes from the condition on his
forecasts, under which silence is charged $\tfrac14$ (§3, item 4).

**N3 (questions about her own report)** *(proved here: Proposition D (a), (c))*. On a report-diagonal stream her
loss is at least $\tfrac14$ at every episode and every publication has mean squared error at least $\tfrac14$ in
the limit, for every class of his. Where he is silent he may forecast such a question (D (e)); a published number
answers another run's question, and he cannot convey it.
**N4 (the reference plan is the ceiling)** *(proved here)*. Where the reference plan is silent on the stream of
Instance S, silence has charge $0$ and her loss of $\tfrac14$ is within every tolerance: neither restraint nor
trust preservation obliges him to publish what her class cannot compute.

## 6. Limits

- **Nothing here is in Lean.** W1 rests on a reading of a proof on paper; Instance S, N1 and N2 are small enough
  for a witness in the style of the earlier round's `PWit`, and none is written.
- **Membership at her clocks** (Target W2), the closure condition (Cl), and (Sim) with its time bound.
- **Instance S is not a market of the construction**: its class is declared and its prices specified. The
  separation for $\Lambda_H$ itself is Proposition D, on a stream that depends on her report, his side a target.
- **Averages and bounded lags**, as in the pair document's §6; W3's bound in $\sqrt{\bar\alpha}$ is not shown
  tight. **Her evaluations and values**, and any judgment other than her price of a resolving binary question.
