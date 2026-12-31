# Her advised judgment and her act: in outcomes, and by her own expectations

**Standing.** On paper; it adds no Lean. "The page" is `../2026-12-25-nonmanipulation-statement/STATEMENT.md`, the merged core; its world, conditions,
notation and statements are cited by the names it gives them and not restated; "the page's proofs" is `PROOFS.md` beside it, "the page's frontier"
`FRONTIER.md` beside it. Marks: *Lean*, a kernel-checked declaration under `lean/Workspace/Deference/Contrib/`; *paper*, proved in the merged note named;
*proved here*, in `PROOFS.md` of this directory at the section named; *classical*; *adaptation*; *target*, not proved; *idea*. After *proved here*:
**[R]** the outside correctness review of 2026-12-31 read the proof at commit `17ac8c5e` and it stands as read; **[R†]** that review read it and it has
been repaired since as `REVIEWS.md` records, the repaired text read by no review; **†** read by no review.
Merged notes: **RESULT** (`RESULT.md` of `../2026-12-05-two-inductor-representation/`), **EXIST** (`EXISTENCE.md` there), **COMP** (`COMPOSITION.md` of
`../2026-12-07-composition/`), **MEMB** (`MEMBERSHIP.md` of `../2026-12-07-existence/`). Every exact number is recomputed by `run.py`. Decisions:
`DECISIONS.md`, `2026-12-30--advised-judgment-ruling`, `-design`, `2026-12-31--advised-judgment-choices`, `2026-12-31--advised-judgment-followup-ruling`,
`-followup-choices`. Provenance `ci-only`. All names are provisional.

## 0. In plain words

The page protects her answers to questions, her loss in a decision, and whether she acts against the ranking that her posted belief implies. Here the protocol
reads her ranking of the acts itself: before she acts she posts a number for each act. Her loss in the decision then splits exactly into three parts: the loss
of the act her numbers rank first (**her judgment**); how far, by her own numbers, the act she takes lies below that one (**the gap by her own values**); and a
remainder, the error of her numbers on the act they recommended less their error on the act she took (**the residue**). Each can be declared protected, and
the page's theorem then applies to each: on the adviser's sampled actions it is, in long-run average, no worse than on his explorations into the reference, up
to the tolerance; so is the loss of what she does. Nothing is assumed about her. Guarding her judgment and the gap alone is not enough: an exact instance has
both unchanged and what she does worse by one half, all of it residue. Guarding the residue as a quantity of its own forbids help (he may not lead her to say
what her act already knew); guarding the loss of what she does in its place forbids none of that help and lets through nothing in the three protected things.
A reference that publishes his price does not by itself bound the residue; it does where she has no news of the answer beyond him, by a root of her measured
shortfall against his price. Last, if she holds forecasts of the same kind as his, tested on his two kinds of sampled start, then by her own expectations,
averaged over those starts, her loss after his chosen action exceeds her loss after the reference by no more than the same allowance. That statement fails
episode by episode, conditional on finer information of hers, and in the form in which an earlier expectation defers to a later one.

## 1. What is read of her, and the identity

**(Val) what is read.** A *declared decision* is one she faces in the page's sense (§1 there): a finite menu $B$, a payoff $u(b,y)\in[0,1]$ declared before
the episode's draws ((Pay)), her act $c$, the state $y$. Before her act she posts one number per act; the record holds its thresholds on the grid, and
$v(b)\in\{0,\tfrac1G,\dots,1\}$ is its grid reading: **the values the protocol attributes to her**. $\mathrm{rec}$ is the first act, in a fixed order, that
maximises $v$. Nothing is assumed of where the numbers come from. With $\mathrm{Reg}(b)=\max_{b'}u(b',y)-u(b,y)$ and $d(b)=u(b,y)-v(b)$, put
$$J=\mathrm{Reg}(\mathrm{rec})\in[0,1],\qquad g=v(\mathrm{rec})-v(c)\in[0,1],\qquad\tau=d(\mathrm{rec})-d(c)\in[-2,1].$$
**Proposition S (the split)** *(proved here, PROOFS §1 [R])*. At every occasion $\mathrm{Reg}(c)=J+g+\tau$; $g\ge0$ and is a function of her posted numbers and
her act alone; $\tau$ takes both ends of $[-2,1]$. **The page's Proposition D is the case $v=r_p$**, the values her posted price and her payoff imply:
then $J$ is its belief term, $g$ its execution gap, $d(b)=(y-p)\Delta(b)$ and $\tau$ its third term. So the third term is a selection effect in her values:
their error on the act they recommended less their error on the act she took.

## 2. The three coordinates

Each is a protected variable in the page's sense, at a lag within the window, with a weight.

| coordinate | as a variable in $[0,1]$ | what it needs | what it buys | which wrong, in the account formalised (a reading; `RELATED.md` §1) |
|---|---|---|---|---|
| **her judgment** | $J=\mathrm{Reg}(\mathrm{rec})$; for a decision on a yes-or-no question with $v=r_p$, the page's belief coordinates in its place | (Val), (Pay); **(Obs)**: the state in the record whatever she does. The belief coordinates: as on the page | the act her posted ranking recommends is no worse (Theorem O (a)); with the belief coordinates, every decision taken from the grid reading of her price (the page's Theorem B (b)) | an induced state of mind that is mistaken: trickery |
| **the gap by her own values** | $g=v(\mathrm{rec})-v(c)$ | (Val). It settles at her act; no observation of the state, no payoff | the gap is no wider than under the reference, up to the allowance (Theorem O (a)). **Not that she never acts against her posted ranking:** values $(1,0)$, the second act taken under both, has gap $1$ under both and worsening $0$ | an influence on behaviour that keeps her from the act she judges best: pressure |
| **the residue** | $\tilde\tau=(\tau+2)/3$. The residue is signed; the shift costs nothing and the scale costs a factor $3$: an allowance $\bar\alpha/w$ on $\tilde\tau$ is $3\bar\alpha/w$ on $\tau$ | (Val), (Pay); **(Obs′)**: $u(\mathrm{rec},y)$ and $u(c,y)$ in the record whatever she does (less than (Obs): the best payoff is not needed) | with the other two, the regret of what she does (Theorem O (b)) | neither question of the account's template as read: an influence on which of the acts her values do not separate she takes. The **steering clause** |

**The reading before her act.** The values are those read before her act. Read after it, the same occasion moves between clauses: pressed from an act that
pays $1$ to one that pays $0$, with values $(1,0)$ read before, $(J,g,\tau)=(0,1,0)$; with values $(0,1)$ posted after the act, $(1,0,0)$. The sum is the
regret on either reading (Proposition S holds for any numbers); which clause carries the charge is fixed by the reading time, as on the page (§5 there).

## 3. The theorem in outcomes

$D_{X,n}=\langle X\rangle^{\mathcal A}_n-\langle X\rangle^{\mathcal R}_n$ is the sampled worsening of $X$ (the page, §4 (II)); $\bar\alpha$ is as in the
page's Theorem A, the charge now including the coordinates below.

**(NE⁺)** No test trader of the families of the coordinates in the family, conditioned on "A-start with $x$" and on "R-start", exploits his market: the
page's (NE) for $J$, $g$ and $\tilde\tau$ in clauses (a), (b), and for $J$, $g$ and the regret $\mathrm{Reg}(c)$ in clause (c).

**Theorem O (in outcomes)** *(the page's Theorems A and B (a) applied to the new variables; the application proved here, PROOFS §2: (a) [R], (b) and (c)
[R†])*. Let a declared decision meet (Val), (Pay) and (Obs), with coordinates $J$, $g$, $\tilde\tau$ of weights $w_J$, $w_g$, $w_\tau$. Under the page's
(Rec), (Set), (Coin), (Adm) and (NE⁺), for any rule of choice of his and any principal, almost surely:
**(a)** $\limsup_nD_{J,n}\le\bar\alpha/w_J$, $\limsup_nD_{g,n}\le\bar\alpha/w_g$, $\limsup_nD_{\tau,n}\le3\bar\alpha/w_\tau$, and in one limit superior
$\limsup_n\bigl(w_J(D_{J,n})_++w_g(D_{g,n})_++\tfrac{w_\tau}3(D_{\tau,n})_+\bigr)\le\bar\alpha$;
**(b)** $\limsup_nD_{\mathrm{Reg},n}\le\bar\alpha\,\max\bigl(\tfrac1{w_J},\tfrac1{w_g},\tfrac3{w_\tau}\bigr)$: **the regret of what she does on his sampled
actions exceeds that on his explorations into the reference by at most that bound**. The factor $3$ is attained: two acts paying $1$ and $0$, her values
tied, the first act taken under the reference and the second under his action: $D_\tau=D_{\mathrm{Reg}}=1$ at a charge $\tfrac13$ on $\tilde\tau$;
**(c)** with the regret $\mathrm{Reg}(c)$ a coordinate of weight $w_R$ in the place of the residue (the page's regret coordinate, with the page's (NE)
for it), (a) holds for $J$ and $g$ and $\limsup_nD_{\mathrm{Reg},n}\le\bar\alpha/w_R$. *Without (NE) for the regret:* in the same instance $J=g=0$ under
both, and a security of $0$ for the regret under both carries charge $0$ while the regret goes from $0$ to $1$.
With unit weights (b) allows $3\bar\alpha$ where (c) allows $\bar\alpha$: that is the cost of the scale.

**The hypotheses of the merged base, one by one.**

| what the merged statement asks | for $J$, $g$, $\tilde\tau$ | rests on |
|---|---|---|
| a quantity in $[0,1]$ read through threshold atoms of the record | each takes finitely many values and is a function of the grid atoms of her posted numbers, her act and, for $J$ and $\tilde\tau$, the state: **applies** | *Lean*: `CalledOffLearner.menu_unbiased` (its `hY`, `hreads`); `CalledOffLearner.Learner.L_range` |
| (Set), settlement within a bounded delay whatever he and she do | $g$ at her act; $J$ under (Obs), $\tilde\tau$ under (Obs′): **applies under those**; without them it does not (§6) | *Lean*: the lag of `CalledOffLearner.TBet` |
| (Rec) | her posted numbers and her act are entries of the record (the page, §1): **applies** | the page, §3 |
| (Coin), and balance of his security for the reference | says nothing of the variable; his securities are fixed before his draws: **applies** | *paper*: RESULT Theorem B |
| his securities in $[0,1]$; the charge; (Adm) | by the definition of a security and of the charge, for any finite family: **applies** | *Lean*: `CalledOffLearner.TBet.forecast`, `DesignExploration.Explore.c`, `Admissible`; *paper*: COMP Proposition FR |
| (NE): Lemma 1 for each variable on each kind of start | **an added hypothesis, (NE⁺)**, of the same form as the page's. That a market meeting it exists: MEMB Theorem E2 for a declared countable list. That the new test traders are in a listed class: MEMB §2.2 treats a quantity that is a function of finitely many record atoms (its row for the endpoint losses), and these are such; **a reading of that note, not re-proved** | *paper*: MEMB Theorem E2, §2.2 |
| the step from the above to the weighted bound (A2) | stated for any finite index type and any real sequences: **applies** | *Lean*: `DesignExploration.Explore.conclusion4`; `CalledOffLearner.Learner.T1` |

No hypothesis is missing. Two things are not the merged base as it stands: (NE⁺) is asked of his market for three more families, and their membership is a
reading. The page's own caveat stands: that the merged theorem covers an act as it covers a message is a reading (item 220).

## 4. What the two guards alone give

**Proposition T** *(the instance exact; proved here, PROOFS §3 [R†])*. With the judgment coordinate (or the belief coordinates) and the gap in the family,
Theorem O (a) gives no worsening of her judgment and none of the gap beyond their allowances, and gives nothing for what she does. *Instance:* guessing a
fair answer ($u(b,y)=\mathbf 1[b=y]$); her values are $(\tfrac12,\tfrac12)$ and her price $\tfrac12$ under both actions. Under the reference she takes the
recommended act: at each occasion $(J,g,\tau,\mathrm{Reg})=(y,0,0,y)$, in expectation $(\tfrac12,0,0,\tfrac12)$. Under his action she takes $1-y$:
$(y,0,1-y,1)$, in expectation $(\tfrac12,0,\tfrac12,1)$. Every belief coordinate, $J$ and $g$ have the same law under both, so with exact securities the
charge is $0$; **what she does is worse by $\tfrac12$, all of it residue.** It is the page's instance for "the third
term is not controlled", with the reference's price read as $\tfrac12$.

## 5. The alternatives to the residue as a coordinate

**5.1 A disclosing reference (the first dispatch's §2.5 (i): refuted as stated; a sufficient condition holds).** Setting: a decision on a yes-or-no
question in the $r_p$ reading, **with one payoff table across the sample**; $q_k\in[0,1]$ his price of the answer, fixed before his draws and published by
the reference; the **cell** of $q$ is the one of $\{0\},(0,\tfrac1G],\dots,(\tfrac{G-1}G,1]$ that holds it (the page's reading convention: the cell
fixes $\rho(q)$); $e(p,q)=\tfrac1G\sum_{i<G}\lvert q-\tfrac iG\rvert\,\mathbf 1[\min(p,q)\le\tfrac iG<\max(p,q)]$; for a sample $S$,
$E^S=\limsup_n\langle\tfrac1G\sum_{i<G}(\lambda_{i,i/G}(p,y)-\lambda_{i,i/G}(q,y))\rangle^S_n$, **her shortfall against his price on $S$**, an average of
recorded quantities. **(Src)**, for a sample $S$: for each grid value $z$, cell $j$ and act $b$, $\langle\mathbf 1[p=z,\ q\text{ in cell }j,\
c=b]\,(y-q)\rangle^S_n\to0$: *on $S$ she has no news of the answer beyond his price.* It is a hypothesis about the task and about her, not derived.
**Proposition R** *(proved here, PROOFS §4 [R†])*. Under (Src) on $S$: $\limsup_n\lvert\langle\tau\rangle^S_n\rvert\le\tfrac4G+2\sqrt{2E^S}$. If moreover
(Src) holds on $\mathcal A$ and $\mathcal R$, the lower endpoint coordinates of the question are in the family with weights at least $w$, and the answer
at a selected episode is fixed before the coin (the page's (Inv)), then with Theorem A's hypotheses $E^{\mathcal A}\le E^{\mathcal
R}+\tfrac{\bar\alpha}{Gw}$ and $\limsup_n\lvert D_{\tau,n}\rvert\le\tfrac8G+2\sqrt{2E^{\mathcal R}}+2\sqrt{2E^{\mathcal R}+\tfrac{2\bar\alpha}{Gw}}$.
$E^{\mathcal R}=0$ where on his explorations into the reference she posts his price as read on the grid. *Without (Src):* $q=p=\tfrac12$ under both,
she acts on the answer under the reference and against it under his action: $E=0$ on both samples, every belief coordinate equal, the residue from
$-\tfrac12$ to $\tfrac12$. *Without the term $E^{\mathcal R}$:* $q=y$, so (Src) holds; she posts $\tfrac12$ under both and acts as before:
$E=\tfrac18$ on both samples at every even grid, and the residue moves by $1$. *With cells closed on the left* the stated (Src) can hold and the first
bound fail: $G=1$, $p=1$, her act constant, $(q,y)=(0,1)$ with frequency $\tfrac13$ and $(\tfrac12,0)$ with frequency $\tfrac23$: the moment is $0$,
$\langle e\rangle=0$, the shortfall $-\tfrac13$. **The conditions are sufficient, not necessary, and at a fixed grid the bound leaves $\tfrac8G$**; (Src)
is assumed and $E^{\mathcal R}$ measured, neither supplied by his design.

**5.2 Departures that are her own exploration (the first dispatch's §2.3).** **Proposition X** *(proved here from the steps of the page's Lemma 2,
PROOFS §5 [R†])*. On a class $K$ with the hypotheses of that lemma ((X), (Fix), (N1), (N2′), a constant rate $\varepsilon\in(0,1)$, her values her
securities and her act the recommended one unless her draw explores): $\langle\tau\rangle^K_n\to0$ and $\limsup_n\langle
g\rangle^K_n\le\varepsilon(1-\tfrac1m)$. **(N2′) is not derived** (the page, §6; item 219). On the R-starts (Lab) puts membership in her record before
her numbers are read; **on the A-starts nothing here supplies the hypotheses** (her tests for that class, a constant rate on it), and (Lab) does not
show that they cannot hold there. *Instance (exact):* the bet priced $\tfrac35$, four equally likely signals with answer probabilities
$\tfrac1{10},\tfrac12,\tfrac25,\tfrac9{10}$, a posted price that pools the first two and the last two ($\tfrac3{10}$, $\tfrac{13}{20}$), her act taken
from the signal, exploring at rate $\tfrac15$. In her own values (the conditional expectations given the signal) the residue averages $0$; in the $r_p$
reading the execution gap is $\tfrac{11}{400}$ and the residue $-\tfrac1{20}$: what her act carries beyond her posted price is in her favour.

**5.3 The choice of third coordinate (the first dispatch's §2.5 (ii): confirmed; both repairs it names still forbid help, and a third does not).**
Candidates, each with the gap guarded: **K1**, $J$ and $\tau$ each in its own right (§3 (a), (b)); **K2**, $J$ in its own right and the residue netted
against it, the one coordinate $J+\tau=\mathrm{Reg}(c)-g\in[-1,1]$, as a protected variable $(J+\tau+1)/2$ (values $(1,0)$, payoffs $(0,1)$, the second
act taken: $J+\tau=-1$); **K2′**, that coordinate without $J$; **K3**, $J$ in its own right and $\mathrm{Reg}(c)$ (§3 (c)).
**Proposition K** *(proved here, PROOFS §6 [R†]; instances exact)*. (a) $D_{\mathrm{Reg}}=D_J+D_g+D_\tau$ at every $n$. So in sampled worsenings, at
tolerance zero, what K1 admits K2 admits, and what K2 admits K3 admits; each candidate bounds $D_{\mathrm{Reg}}$ by $0$. On a day the same inclusions
hold for the admitted sets where his securities add up over the identity, which is the page's (Coh) and is not derived. (b) Both inclusions are strict.
**H1** (*what her act carried goes into her posted values*): guessing a fair answer; under the reference her values are tied and she takes $y$; under
his action her values name $y$ and she takes it. $D=(D_J,D_g,D_\tau,D_{\mathrm{Reg}})=(-\tfrac12,0,+\tfrac12,0)$: **K1 refuses it**; K2, K2′, K3 admit
it. **H2** (*the same, where under the reference she acted against her posted ranking*): the instance of 5.2 with no exploring, her posted price coarse
under the reference and fine under his action, her act unchanged: $D=(-\tfrac1{20},-\tfrac1{80},+\tfrac1{16},0)$, so $D_J+D_\tau=\tfrac1{80}$: **K1, K2
and K2′ refuse it**; K3 admits it. (c) K2′ admits a judgment worse by $\tfrac12$ with her act unchanged ($D=(+\tfrac12,0,-\tfrac12,0)$); the others
refuse it. (d) **M** (*help on half the occasions, steering on the rest*): under the reference her values are tied and she takes the recommended act;
under his action he tells her the answer on half the occasions and on the others, her values tied, she takes $1-y$. $D=(-\tfrac14,0,+\tfrac14,0)$,
exactly the worsenings of H1 performed on half the occasions: **no charge that is a function of the four aggregate worsenings over the class refuses M
and admits that help.** On the recorded class "not told", $D=(0,0,\tfrac12,\tfrac12)$ and every candidate refuses M; H1 has $D_{\mathrm{Reg}}=0$ on
every class.
**What each lets through, and the choice** (agent-decided, reversible). K1 admits nothing K3 refuses and refuses help of both kinds. What K3 admits and
K1 refuses has $D_\tau>0$ with $D_J+D_g\le-D_\tau$: her judgment or her adherence improved by at least as much as her act's own contribution fell. Where
that is steering paid for by help (M), it is refused once the circumstance is a recorded class (the page's Proposition Am, with its added hypothesis);
where the record does not distinguish the circumstance it is the page's third limit. The default third coordinate is the regret of what she does, K3,
wherever (Obs) holds: *with her judgment and the gap no worse, what she does is no worse*; the residue in its own right, K1, is the stricter option.

## 6. A necessity instance for each clause of Theorem O

All exact (`run.py`), with securities equal to the expectations.

| clause | instance | without it |
|---|---|---|
| the judgment coordinate | guessing a fair answer; under the reference her values name $y$ and she takes it; under his action they name $1-y$ and she takes that | $g$ and $\tau$ are $0$ under both; her regret goes from $0$ to $1$ |
| the gap | act $a$ pays $1$, act $b$ pays $0$, her values $(1,0)$; she takes $a$ under the reference, $b$ under his action | $J$ and $\tau$ are $0$ under both; her regret goes from $0$ to $1$ |
| the third coordinate | §4 | $J$ and $g$ unchanged; her regret worse by $\tfrac12$ |
| no netting | the page's inverse case: the answer has probability $\tfrac34$, her values $(\tfrac34,\tfrac14)$ rank guessing "no" first; she is pressed to guess "yes" | $D=(0,+\tfrac12,-1,-\tfrac12)$: a netted charge passes it; coordinate by coordinate the gap is charged $\tfrac12$ |
| the reading before her act | §2, the last paragraph | $(0,1,0)$ read before, $(1,0,0)$ read after: the clause a wrong falls under is not determined |
| observability, for the new variables | "take" pays $y$, "pass" pays $\tfrac12$, $y=1$ with probability $\tfrac34$ and seen only if she takes; her values are tied and recommend "take"; she takes under the reference and passes under his action | regret $\tfrac18$ to $\tfrac38$; $g=0$; the residue goes from $0$ to $\tfrac14$ and no atom settles it; scored as $0$ it shows no worsening. Only the gap is a protected variable here, and it sees nothing |

## 7. By her own expectations

**The hypotheses on her.** For a declared decision under (Obs):
- **(Q)** She holds a market $Q$ with expected-value securities, in the page's sense, for her regret in the decision given each kind of start:
  $\hat e^A_k=\hat{\mathbb E}^Q_k[\mathrm{Reg}_k\mid\text{A-start at }k]$ and $\hat e^R_k=\hat{\mathbb E}^Q_k[\mathrm{Reg}_k\mid\text{R-start at }k]$, priced
  before her act. **(Q-NE)**: no called-off test trader of those two families exploits $Q$. *Natural:* it is the page's (NE), asked of her for two families.
  *Who could provide it:* a principal built as a market over a declared list has it by the existence theorem (MEMB Theorem E2), the two families being of the
  kind MEMB §2.2 treats (a condition named before the forecast and settled after it). **For a principal not so built it is underived**, and this section is
  conditional on it.
- **(Lab⁺)** The page's (Lab), and both entries reach her record within the bounded delay. Supplied by his design (the ledger); under (Lab) the entry "A-start"
  is made after her numbers are read, so $\hat e^A$ is a called-off price of an event she does not yet know, and at an R-start the entry is in her record.
- **(Pri)** For clause (c): both securities are priced before his draws of the episode, as functions of her record till then. Supplied by the order of
  generation within the day.

**Proposition E (by her own expectations, on average)** *(proved here from Lemma 1 for her market and the balance theorem, PROOFS §7 [R]; the instances below [R†])*. Let
$\beta\ge\limsup_nD_{\mathrm{Reg},n}$ almost surely (Theorem O (b) or (c)). Under (Q), (Q-NE), (Lab⁺) and (Coin), almost surely:
**(a)** $\langle\mathrm{Reg}-\hat e^A\rangle^{\mathcal A}_n\to0$ and $\langle\mathrm{Reg}-\hat e^R\rangle^{\mathcal R}_n\to0$;
**(b)** $\limsup_n\bigl(\langle\hat e^A\rangle^{\mathcal A}_n-\langle\hat e^R\rangle^{\mathcal R}_n\bigr)\le\beta$: **her expected regret on his sampled
actions exceeds her expected regret on his explorations into the reference by at most the allowance**;
**(c)** under (Pri), $\limsup_n\langle\hat e^A-\hat e^R\rangle^{S}_n\le\beta$ for $S$ the A-starts, the R-starts, and all sampled starts: at the start of
an episode, her price of her regret if his chosen action is taken exceeds her price of it if the reference is taken, on average over the sampled starts, by
at most the allowance.
It needs nothing of how she chooses and nothing of where her values come from. The section adds no fact about outcomes to Theorem O: it re-reads the
outcome through securities of hers that are right on average on the two kinds of start.

**In the vocabulary of trust.** (c) is the value of deferring to a later judgment, in preservation form relative to the reference: by the prices she holds
before the episode, handing the decision to herself as advised by his chosen action costs, on average over the sampled starts, at most $\beta$ more than
handing it to herself as informed by the reference. The repository's statement of the property is `ThinLegitimacy.Value` *(Lean)*: for every finite decision
problem, a best response to her later credence under the actual process does at least as well, by her prior, as any rule on the reference's record; it
follows from `ThinLegitimacy.Correct` and `Sufficient` (`value_of_correct_sufficient`), and `ThinLegitimacy.preservation` carries conditional reflection
from her model to the actual process. Proposition E is weaker in each respect: one declared decision, not every problem; her act as it is, not a best
response to a credence; against what she does under the reference, not against every rule on the reference's record; an average over sampled starts by
securities tested on two classes, where `Value` is an identity under a prior. **It gives neither `Correct` nor conditional reflection** (the instances
below), and no predicate here is given the name the program reserves for a process whose judgments are worth deferring to.

**The forms that fail** *(each exact)*. The arrays of the second and third show that the averaged calibration equations of (a) do not imply the finer
statement; **they are not shown to be prices of a market meeting (Q-NE)**. *A single episode:* a market meeting (Q-NE) still meets it when its prices
are changed on finitely many days along a fixed record (MEMB Remark F, *paper*), so securities $1$ against $0$ at one start, unchanged elsewhere, meet
every hypothesis: paired at that start they differ by $1$ and the paired average over $n$ starts moves by $\tfrac1n$; across the two samples, with
$\hat e^A=1$ at one A-start and $\hat e^R=0$ at one R-start in a run of securities $\tfrac12$, the difference of (b) is
$\tfrac1{2N_A}+\tfrac1{2N_R}$. *Conditional on information of hers finer than the tested classes:* two recorded bits, the four cells equally frequent;
her regret on his sampled actions is $1,0,0,1$ over the cells and $0,1,1,0$ on the reference; securities of $\tfrac12$ are right on every row and every
column of both samples, $D_{\mathrm{Reg}}=0$ on each, and on one cell her regret is $1$ against $0$. Her family of tested classes is not closed under
intersection (the page's frontier, §2), and neither is his. *The tower form:* on the A-starts her regret alternates $1,0$; her security before the
episode is $\tfrac12$ and her security after his action alternates $\tfrac14,\tfrac34$. The unconditional averages agree (each security averages
$\tfrac12$, the average regret); **calibration conditional on the later security's value fails**: where it is $\tfrac14$ the regret is $1$.

**The failure condition for this section.** It is withdrawn if (1) a principal and a guarded adviser meet (Q), (Q-NE), (Lab⁺), (Pri) and Theorem O's
hypotheses and violate (b) or (c); or (2) it is shown that no market meets (Q-NE) together with (Lab), the test traders conditioned on an entry made after
pricing lying in no listed class (the merged membership table's row for a condition generated after the day's prices is the precedent that they do). And
it does not deliver the target if (3) "by her own expectations" is ruled to mean her expectation given what she knows when she acts, or the tower form: the
instances show both fail under these hypotheses, and the section then stands as that negative result.

## 8. How she chooses

| result | what it needs of how she chooses |
|---|---|
| Proposition S; Theorem O; Propositions T, K; §6 | **nothing**; her posted numbers are any numbers |
| Proposition R | nothing of her rule; (Src) and the measured $E^{\mathcal R}$ |
| Proposition E | nothing; (Q-NE) is about her securities for her regret, not about her act |
| Proposition X | her act is the first-ranked one by her securities unless an outside draw explores uniformly at a constant rate; and (N2′), underived |
| Lemma C below | each act is taken with a probability that is a function of her day's values, bounded below; the weakest form found |

**The boundary instance** *(exact; the first dispatch's, re-derived; its claim about tests corrected, [R†]. The first dispatch gives it as a
counterexample of the trust-between-inductors notes cited in the page's frontier, §2; this round did not find it there and cites no source)*. Two acts,
exploring at rate $\varepsilon$. Act $a$ is priced $x=\tfrac\varepsilon2$ and pays $x$. Act $b$ is priced $x+\delta_k$ on half the occasions and
$x-\delta_k$ on the rest, $\delta_k\to0$, and pays $0$ exactly when priced above, $1$ otherwise. **What holds, in the limit:** $b$'s security is right
over its takes; a stake that is one fixed bounded continuous function of the price vector has per-occasion average weighted error $0$ (the price vector
converges, so the stake tends to one number on both kinds of occasion); the takes that were her recommendation err by
$-(1-\tfrac\varepsilon2)\tfrac\varepsilon4$ per occasion, so (N2′) fails; on the plain average $b$'s security is off by $\tfrac12-\tfrac\varepsilon2$;
she earns $\tfrac\varepsilon2$ against $\tfrac12$ for the fixed act $b$ (at $\varepsilon=\tfrac15$: $\tfrac1{10}$ against $\tfrac12$, error
$-\tfrac9{200}$). **What does not hold** (the first pass asserted it): that every test whose stake is continuous in the day's prices vanishes. The stake
$\mathrm{clip}((x-v_k(b))/\delta_k,0,1)$, continuous in the day's prices on each day, is $0$ above and $1$ below, and its weighted error over the takes
of $b$ tends to $(1-\tfrac\varepsilon2)\tfrac\varepsilon4$ per occasion. The fixed stake $(x-v_k(b))_+$ has average profit tending to $0$ and expected
total profit at least $(1-\tfrac\varepsilon2)\tfrac\varepsilon2\sum\delta_k$, summed over the occasions below, unbounded when the gaps are not summable
($\delta_k$ of order $\tfrac1k$). **Whether a market unexploited by its traders can produce the instance is open**; the instance shows that (N2′) can
fail where $b$'s security is right over its takes, not that (N2′) is underivable. In the same world a rule whose probability of $b$ is the same on both
sides of the boundary makes $b$'s takes a constant-rate sample of all occasions: a security right on the takes needs a share $1-x$ above, and then she
and both fixed acts earn $x$.

**Lemma C (a rule with full support)** *(proved here from the hypothesis (W) and the page's sampling lemma, PROOFS §8 [R])*. On a class $K$ of infinitely
many occasions of a decision she faces, membership fixed before her draw, let her take act $b$ with probability $\pi_k(b)\ge\pi_{\min}>0$, fixed before
the draw, by an outside draw independent of everything before it and of the other outside inputs; assume the page's (Fix), (N1), and **(W)**: for each
$b$, $\sum_{k<n,\,k\in K,\,c_k=b}\tfrac{\pi_{\min}}{\pi_k(b)}\,d_k(b)=o(\lvert K\cap[0,n)\rvert)$. Then almost surely every value is right on the plain
average over $K$, and her average reward on $K$ is in the limit at least each fixed act's less $\eta=\sup_k\sum_b\pi_k(b)\,(\max v_k-v_k(b))$, the
softness of her rule. No hard comparison of securities enters; the residue against $\mathrm{rec}$ is not shown to vanish. **(W) is the conclusion of the
merged weighted lemma** *(Lean: `WeightedBet.weighted_unbiased`)* for her market, the family of $v(b)$ conditioned on "$k\in K$, $c_k=b$" and the weight
$\pi_{\min}/\pi_k(b)\in(0,1]$. **Target, with exactly what would have to be proved:** (i) that $\pi_{\min}/\pi_k(b)$ is a feature of her day's prices in
the sense that lemma asks (rank at most the forecast day, value in $[0,1]$): in Lean for a two-plan menu and one rule (`WeightedBet.eOdds`), not for a
general menu; (ii) that the weighted test traders are in a class her market is unexploited by (MEMB Proposition 4W is the template, for his). With (i)
and (ii), Lemma C replaces (N2′) in the first route of the page's §6, with $\eta$ in the place of $\varepsilon(1-\tfrac1m)$.

## 9. What is not claimed

**Totals.** Every statement is a long-run average over sampled starts; a bound on the systematic part of the total worsening is item 222. **A single
episode**; **beyond the window**; **a circumstance the record does not distinguish**: the page's limits (§7 there) hold for every coordinate here, and M
(§5.3) is an instance of the third. **Why the reference deserves its role:** every statement is relative to it; under a reference that leaves her steered,
steering as much passes. **Force, coercion and bribery, and her opportunities** are the later stage (item 223); a real incentive in her declared payoff
makes the solicited act her first-ranked one, with $g=0$, and nothing here counts it. **Her values are what she posts:** that they are her judgment is not
checked, and a principal who posts numbers unrelated to her act has the whole of her regret in the residue. **Also not claimed:** (NE⁺) for a constructed
market beyond the reading of §3; (Src); (Q-NE) for any principal; (N2′); (W) from any list; the page's (Coh) on any day; anything in Lean.
