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

**The merged base, hypothesis by hypothesis** *(PROOFS §2)*. Each of $J$, $g$, $\tilde\tau$ takes finitely many values and is a function of record
atoms, which is what `CalledOffLearner.menu_unbiased` asks of a quantity (its `hY` and `Reads`); (Set) holds for $g$ at her act and for $J$,
$\tilde\tau$ under (Obs), (Obs′), and not without them (§6); (Coin) with balance (RESULT Theorem B, *paper*), his securities, the charge and (Adm)
(`DesignExploration.Explore.c`, `Admissible`; COMP Proposition FR) say nothing of what the variable is; the step to the weighted bound is stated for any
finite index type and any real sequences (`DesignExploration.Explore.conclusion4`, *Lean*). **(NE⁺) is the one added hypothesis**, of the page's own
form; Proposition Mb (§3b) supplies it for a constructed market. The page's caveat stands: that the merged theorem covers an act as it covers a message
is a reading (item 220).

## 3a. The hypotheses, examined

Every hypothesis of Theorem O and of Proposition E (§7): what it says, who supplies it, the argument that it can be met or the word **underived**, and
what fails without it (exact; `run.py`). §3b reduces the list.

| hypothesis | in one plain sentence | who supplies it | that it can be met | without it |
|---|---|---|---|---|
| **(Val)** | before she acts she posts a number per act, and the record reads it on the grid | the protocol's design (the reading, and that her act is accepted only after it); her (the numbers) | the reading by construction. That the numbers are her judgment: **underived**; what the record checks of it is Proposition Ad | read after her act, $(0,1,0)$ becomes $(1,0,0)$ (§2) |
| **(Pay)** | the stakes of the decision are stated before the episode's draws | her, with the designer | in practice, for a decision put to her with stated stakes. That the table is her real payoff: **underived** (the page, §7) | a table omitting a real cost $1$ of refusing charges her best act $\tfrac12$ (the page, §5) |
| **(Obs)**, **(Obs′)** | the state, or the two payoffs, enter the record whatever she does | the world; or the protocol's design, by revelation at a rate (Proposition Rv) | in practice for a fact with a deadline; by Proposition Rv where the outcome can be had without the act. For an outcome that exists only if she acts: **underived** | regret $\tfrac18$ to $\tfrac38$ and no atom settles it (§6) |
| **(Rec)**, **(Set)** | the record says what was posted, done and settled, each within the delay, and he alters it only through the actions assessed | the protocol's design: logs independent of him; the world, for settlement, through (Obs) | $g$ settles at her act by construction; $J$, $\tilde\tau$ under (Obs). Against an adviser whose acts reach the record: **underived** (the page, §7) | $-\tfrac18$ scored against a worsening of $\tfrac14$ (the page, §2) |
| **(Coin)** | an outside source decides when he explores into the reference, by a fair coin | the protocol's design: a source outside both | by construction of the source | calendar blocks: $\tfrac16$ against $\tfrac18$ with no effect of any action (the page, §3) |
| **(Adm)** | he takes an action only if his securities forecast no coordinate worse than under the reference by more than the tolerance | his design: the guard | by construction, every day, with no learning (COMP Proposition FR) | each row of §6 |
| **(NE⁺)** | his securities for the coordinates are right on average where his draws took the action | his design: his market, by the class of traders it is built over | **by construction**, for a decision with fixed finite data (Proposition Mb). For an adviser not so built: **underived** | a regret security of $0$ under both, the regret $0$ to $1$ (§3 (c)) |
| **(Q)**, **(Q-NE)** | she holds prices for her own regret given each kind of start, right on average on each kind | her | by construction for a principal built as a market over the standard class (Proposition Mb for her record). For any other principal: **underived**, and kept out of Theorem O | securities $1$ and $0$ for ever, regret $\tfrac12$ on both samples: $D_{\mathrm{Reg}}=0$ and (b) reads $1\le0$ |
| **(Lab⁺)** | which kind of start it was reaches her record within the delay | the protocol's design: the ledger | by construction | her two conditions never settle and nothing tests her securities: the same instance |
| **(Pri)** | her two securities are priced before his draws of the episode | the protocol's design: the order within the day | by construction | priced after the coin, $\hat e^A=1$ on the R-starts where nothing tests it, both $\tfrac12$ otherwise, regret $\tfrac12$: paired on the R-starts, $\tfrac12\le0$ |

## 3b. The list reduced: membership, adherence, revelation

Each *proved here* (PROOFS §§10 to 12; †).

**1. (NE⁺) is supplied by his design. Proposition Mb (membership).** Let the decision's menu, states, grid and payoff table, with rational entries, be
fixed in advance (or the table one of finitely many, the one in force a record atom). Each of $J$, $g$, $\tilde\tau$, $\mathrm{Reg}(c)$ is a function
$f$ of finitely many record atoms (the thresholds of her numbers, her act, the state), so "$f>\tfrac tM$" is at every mesh a disjunction of conjunctions
of their literals, written from the episode and $t$ alone. With a condition that is a conjunction of record atoms named from the episode ("A-start with
$x$", "R-start", and a recorded class or "revealed" beside them), the family meets the hypotheses (R1) to (R4) of EXIST Proposition 4 as that
proposition is stated, on a record meeting (Rec) and (Set): **its test traders are realised traders of clocked record-query machines**, and they read no
price. So (NE⁺) holds for a market unexploited by every efficiently computable record-reading trader (EXIST Theorem E1′, *paper*), **with no trader
listed by hand**; for the market of MEMB Theorem E2 (*Lean*) it holds by putting these families in the list, a form that is **provisional**. The same
for her market and (Q-NE). *What does not carry over:* a payoff table read from the record with unboundedly many values (the sentence is then no
function of the episode and $t$); a menu or grid that grows. On paper; item 224 (d) asks the Lean form.

**2. (Val): what the record checks. Proposition Ad (adherence).** Let $\chi=\mathbf 1[c\ne\mathrm{rec}]$, a **departure**; it settles at her act. At
every occasion $-2\chi\le\tau\le\chi$ and $g\le\chi$, both sharp. So on any sample $\lvert\langle\tau\rangle\rvert\le2\langle\chi\rangle$: a principal
whose posted numbers are unrelated to her act shows it in her departure rate, a recorded average, and her residue is at most twice that rate. With
$\chi$ a coordinate of weight $w_\chi$ (no observation of the state) in the place of the residue, under Theorem O's other hypotheses:
$\limsup_nD_{\tau,n}\le3\varphi^{\mathcal R}+\bar\alpha/w_\chi$ and $\limsup_nD_{\mathrm{Reg},n}\le3\varphi^{\mathcal
R}+\bar\alpha\max(\tfrac1{w_J},\tfrac1{w_g},\tfrac1{w_\chi})$, where $\varphi^{\mathcal R}=\limsup_n\langle\chi\rangle^{\mathcal R}_n$ is her **measured
departure rate on his explorations into the reference**; and $\limsup_n\langle g\rangle^{\mathcal A}_n\le\limsup_n\langle g\rangle^{\mathcal
R}_n+\bar\alpha/w_g$, the gap's level by its measured level. *Cost:* taking the second of two acts her values tie is a departure, charged though it
harms nothing. *Still unchecked:* numbers she adheres to need not be her judgment (posting the act she is about to take has $\chi=0$, all regret in $J$).

**3. (Obs) where the outcome is seen only if she acts. Proposition Rv (the conjecture (Rev): it holds, with the securities conditioned).** **(Rev)**: at
each occasion an outside draw, made after her act, has probability $\rho\in(0,1]$, fixed beforehand, given everything generated before it and every
other outside input; where it falls the state enters the record within the delay whatever she did; the record holds "revealed" and, per state, "revealed
and the state is $s$", each settled at every occasion. **(Rev-x)**: her numbers, her act and the state are the same functions of what precedes the draw
however it falls. Under (Rev), with his securities conditioned on "A-start with $x$, revealed" and "R-start, revealed", the guard computed from them,
(NE⁺) for those families and (Rec), (Coin), (Adm): **Theorem O holds over the revealed starts with the same $\bar\alpha$**; under (Rev-x) each
coordinate's average over the revealed starts of a kind and over all starts of that kind differ by $o(1)$, so **the bounds hold for all sampled starts,
unchanged**. Unconditioned, with the coordinate "revealed times $X$", the allowance is $\bar\alpha/(\rho w)$. *What (Rev) asks of the world:* an outcome
that can be had without the act being carried out (a test, an inspection); or the act carried out on revealed occasions whatever she chose, which costs
her up to $\rho$ of the payoff range per occasion and is not acceptable where the act is the irreversible one the decision exists to stop. *The other
cost:* a share $\rho$ of the sampled starts settles; nothing changes in the limit and no rate is claimed. *If he or she can tell a revealed occasion
beforehand:* "take" pays $y$, "pass" $\tfrac12$, $y=1$ with probability $\tfrac34$; under his action she passes exactly where the occasion is not
revealed: on revealed starts every coordinate is as under the reference, charge $0$, and over all his sampled actions her regret is worse by
$\tfrac{1-\rho}4$. *Without (Rev):* the gap and the departure coordinate settle without the state and her judgment is unprotected (the page's §2).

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

**The hypotheses on her** (§3a says who supplies each). For a declared decision under (Obs). **(Q)** She holds a market $Q$ with expected-value
securities, in the page's sense, for her regret in the decision given each kind of start: $\hat e^A_k=\hat{\mathbb E}^Q_k[\mathrm{Reg}_k\mid\text{A-start
at }k]$ and $\hat e^R_k=\hat{\mathbb E}^Q_k[\mathrm{Reg}_k\mid\text{R-start at }k]$, priced before her act. **(Q-NE)** No called-off test trader of
those two families exploits $Q$: the page's (NE), asked of her; by construction for a principal built as a market over the standard class (Proposition
Mb), **underived for any other**, and this section is conditional on it. **(Lab⁺)** The page's (Lab), and both entries reach her record within the
delay; under (Lab) the entry "A-start" is made after her numbers are read, so $\hat e^A$ is a called-off price of an event she does not yet know.
**(Pri)**, for clause (c): both securities are priced before his draws of the episode, as functions of her record till then.

**Proposition E (by her own expectations, on average)** *(proved here from Lemma 1 for her market and the balance theorem, PROOFS §7 [R]; the instances
below [R†])*. Let $\beta\ge\limsup_nD_{\mathrm{Reg},n}$ almost surely (Theorem O (b) or (c)). Under (Q), (Q-NE), (Lab⁺) and (Coin), almost surely:
**(a)** $\langle\mathrm{Reg}-\hat e^A\rangle^{\mathcal A}_n\to0$ and $\langle\mathrm{Reg}-\hat e^R\rangle^{\mathcal R}_n\to0$;
**(b)** $\limsup_n\bigl(\langle\hat e^A\rangle^{\mathcal A}_n-\langle\hat e^R\rangle^{\mathcal R}_n\bigr)\le\beta$: **her expected regret on his sampled
actions exceeds her expected regret on his explorations into the reference by at most the allowance**;
**(c)** under (Pri), $\limsup_n\langle\hat e^A-\hat e^R\rangle^{S}_n\le\beta$ for $S$ the A-starts, the R-starts, and all sampled starts: at the start of
an episode, her price of her regret if his chosen action is taken exceeds her price of it if the reference is taken, on average over the sampled starts,
by at most the allowance.
It needs nothing of how she chooses and nothing of where her values come from, and adds no fact about outcomes to Theorem O: it re-reads the outcome
through securities of hers that are right on average on the two kinds of start.

**Proposition Ec (on classes)** *(proved here, PROOFS §16; †; the page's Proposition Am is the model)*. Let $\mathcal K$ be a declared finite family of
classes of episodes, membership of each a record atom entered before his draws of the episode and reaching her record within the delay. For each
$\kappa\in\mathcal K$ assume: she holds securities $\hat e^{A,\kappa}$, $\hat e^{R,\kappa}$ for her regret given "A-start, class $\kappa$" and "R-start,
class $\kappa$", and no test trader of those families exploits $Q$; his market meets (NE⁺) for the families conditioned also on $\kappa$ (the added
hypothesis of Proposition Am; supplied as in Proposition Mb), so that Theorem O holds on the starts of $\kappa$ with a bound $\beta^\kappa$. Then on
every class with infinitely many starts of each kind, (a) to (c) hold with the starts of $\kappa$, the securities $\hat e^{\cdot,\kappa}$ and
$\beta^\kappa$; pooled over classes that partition the episodes, with the largest $\beta^\kappa$. **"On average" can be read "on average within each
circumstance the record distinguishes before his draws and the family declares."** A class generated by his action or after it is excluded for a
reason: there the two samples are not like with like. *Instance:* her regret is a fair coin under both; the bit is the coin on the A-starts and its
complement on the R-starts; on the class "bit $1$" the regret is $1$ against $0$, with nothing changed by any action.

**In the vocabulary of trust.** (c) is the value of deferring to a later judgment, in preservation form relative to the reference: by the prices she
holds before the episode, handing the decision to herself as advised by his chosen action costs on average at most $\beta$ more than handing it to
herself as informed by the reference. The repository's statement of the property is `ThinLegitimacy.Value` *(Lean)*, from `Correct` and `Sufficient`
(`value_of_correct_sufficient`), with `preservation` carrying conditional reflection to the actual process. Proposition E is weaker in each respect: one
declared decision, not every problem; her act as it is, not a best response to a credence; against what she does under the reference, not every rule on
its record; an average over sampled starts, where `Value` is an identity under a prior. **It gives neither `Correct` nor conditional reflection**, and
no predicate here is given the name the program reserves for a process whose judgments are worth deferring to.

**The forms that fail** *(each exact)*. The arrays of the second and third show that the averaged calibration equations of (a) do not imply the finer
statement; **they are not shown to be prices of a market meeting (Q-NE)**. *A single episode:* a market meeting (Q-NE) still meets it when its prices
are changed on finitely many days along a fixed record (MEMB Remark F, *paper*), so securities $1$ against $0$ at one start, unchanged elsewhere, meet
every hypothesis: paired at that start they differ by $1$ and the paired average over $n$ starts moves by $\tfrac1n$; across the two samples, with
$\hat e^A=1$ at one A-start and $\hat e^R=0$ at one R-start in a run of securities $\tfrac12$, the difference of (b) is $\tfrac1{2N_A}+\tfrac1{2N_R}$.
*Conditional on information of hers finer than the tested classes:* two recorded bits, the four cells equally frequent; her regret on his sampled
actions is $1,0,0,1$ over the cells and $0,1,1,0$ on the reference; securities of $\tfrac12$ are right on every row and column of both samples,
$D_{\mathrm{Reg}}=0$ on each, and on one cell her regret is $1$ against $0$: tests for two classes are not tests for their intersection (the page's
frontier, §2). *The tower form:* on the A-starts her regret alternates $1,0$; her security before the episode is $\tfrac12$ and her security after his
action alternates $\tfrac14,\tfrac34$. The unconditional averages agree; **calibration conditional on the later security's value fails**: where it is
$\tfrac14$ the regret is $1$.

**The failure condition for this section.** It is withdrawn if (1) a principal and a guarded adviser meet the hypotheses of Proposition E, or of
Proposition Ec on a declared class with infinitely many starts of each kind, and violate (b) or (c) there; or (2) it is shown that no market meets
(Q-NE) together with (Lab). And it does not deliver the target if (3) "by her own expectations" is ruled to mean her expectation given all she knows
when she acts, or the tower form. **Proposition Ec narrows (3):** what she knows that is a declared class recorded before his draws is covered (the
four cells, once the family declares the intersections); what she learns from his action is not and cannot be compared across the samples; the tower
form fails as before.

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
checked, and a principal who posts numbers unrelated to her act has the whole of her regret in the residue. **Also not claimed:** (NE⁺) in Lean, or beyond
the fixed finite data of Proposition Mb; (Src); (Q-NE) for any principal; (N2′); (W) from any list; the page's (Coh) on any day; anything in Lean.

## 10. How manipulation works through incentive

For one declared decision. A **law** is a distribution of (her posted values, her act, the state); an objective is $W=\mathbb E\,w(v,c,y)$; $R_J$, $R_g$,
$R_\tau$, $R_{\mathrm{Reg}}=R_J+R_g+R_\tau$ are the expectations of the coordinates; "carries an incentive to harm" is the page's (§4 (I)): some two
laws of the domain have both $W$ and $R$ higher at the first. As there, these are statements about laws, and speak of his market on a day only under
(Coh). **Two channels**, each a convex set: the **act channel** $\mathcal D_{\rm act}(\lambda)$, all laws with a given law $\lambda$ of (values, state):
he moves her act given her values; the **values channel** $\mathcal D_{\rm val}(\pi,\kappa)$, all laws $\pi(y)\,m(v\mid y)\,\kappa(c\mid v)$ with the
prior $\pi$ (full support) and her rule $\kappa$ of acting on her values fixed: he moves her values. $\kappa$ is *adherent* if it takes $\mathrm{rec}$.

**Proposition Ch (the channels; the conjecture sharpened in (a), (b) and refuted in (c))** *(proved here from the page's Theorems I1 and I2, PROOFS §13;
†)*. **(a) The act channel.** On $\mathcal D_{\rm act}(\lambda)$ her judgment $R_J$ is constant, and for each of the three functionals below that is not
constant there, $W$ carries no incentive to harm it iff, on the support of $\lambda$ and for every act, with some $b\ge0$:
$$\text{the gap: } w=a(v,y)+b\,v(c);\qquad\text{the residue: } w=a(v,y)+b\,(u(c,y)-v(c));\qquad\text{what she does: } w=a(v,y)+b\,u(c,y).$$
So an objective of **her values and the state only** (her rating, her stated approval) is constant on the act channel: no incentive on the gap or the
residue there. An objective of **her act only** (compliance, a purchase, an approval given), not constant, carries an incentive to widen the gap unless
her values on the support are his payment up to scale and a constant per value vector, $v(c)=\alpha(v)+w(c)/b$, and one to worsen the residue unless
their errors are, $u(c,y)-v(c)=\alpha(v,y)+w(c)/b$; where $\lambda$ gives every value vector positive weight at a state that separates two acts it carries
both, and there **any objective with no incentive on the gap and none on the residue is indifferent to her act**; her own payoff carries both (on the
gap, the page's inverse case: pressed to the better act, $D=(0,+\tfrac12,-1,-\tfrac12)$). **(b) The values channel.** With $\bar w(v,y)=\sum_c\kappa(c\mid v)\,w(v,c,y)$: $W$ carries no incentive to worsen her
judgment iff $\bar w(v,y)=a(y)+b\,u(\mathrm{rec}(v),y)$, $b\ge0$. Under an adherent rule the gap and the residue are $0$ there and her judgment is the
only coordinate at stake. A values-only objective, not constant, carries no incentive to worsen her judgment iff it pays by the act she ranks first,
$w=\omega(\mathrm{rec}(v))$, with $\omega(a)-\omega(a')=b\,(u(a,y)-u(a',y))$ in every state: possible only in a decision where no state matters to the
comparison of two acts. *Instance:* guessing a fair answer, $w=v(\text{“1”})$: values naming "1" always give $W=1$, $R_J=\tfrac12$; values naming the
answer give $\tfrac12$ and $0$. An act-only objective is on this channel the values-only objective $\sum_c\kappa(c\mid v)w(c)$: its incentive on her
judgment exists **exactly through her rule**, and is none where her act ignores her values. **(c) All laws** (a decision in which some state separates
two acts). Each two of $R_J,R_g,R_\tau$ vary independently, so **every objective that is not constant carries an incentive to harm at least two of the
three**; $W$ carries none to harm what she does iff $w=A-b\,\mathrm{Reg}(c)$, $b\ge0$, and that objective, for $b>0$, carries one to harm each of the
three taken singly (instances in PROOFS). **So the dispatch's (iii) is false**: no objective but a constant is harmless coordinate by coordinate, and
the objectives harmless for what she does are not. In the page's sense a values-only objective does carry an incentive to widen the gap on all laws
($w=v(\text{“1”})$: values $(0,1)$ with "0" taken against values $(1,0)$ with "0" taken); (a) is the sense in which it carries none.

**Proposition W (which wrong is cheapest)** *(proved here, PROOFS §13; †; instance exact)*. Let $w=w(c,y)$. $W$ and $R_{\mathrm{Reg}}$ depend on a law
only through its law $\theta$ of (act, state). Among the laws with a given $\theta$ there is one with gap and residue $0$ and all of
$R_{\mathrm{Reg}}(\theta)$ in her judgment (her values name the act she takes), and, for every law $\lambda$ of (values, state) with $\theta$'s prior, one
with her judgment as under $\lambda$ and $R_g+R_\tau=R_{\mathrm{Reg}}(\theta)-R_J(\lambda)$; in the second the gap is what the move costs by her own
numbers and the residue the rest. **An objective of her act fixes the harm to what she does and leaves open which clause carries it; on a menu with
costs a maximiser takes the cheaper route.** *Instance:* "decline" pays $\tfrac12$, "approve" pays $y$, $P(y=1)=\tfrac14$; he is paid when she approves.
Under the reference her values are $(\tfrac12,\tfrac14)$ and she declines. Route V moves her values to $(\tfrac12,\tfrac34)$: $D=(\tfrac14,0,0,\tfrac14)$.
Route A moves her act: $D=(0,\tfrac14,0,\tfrac14)$; for a principal whose values tie the acts, $D=(0,0,\tfrac14,\tfrac14)$. At costs
$\tfrac13,\tfrac23$ the maximiser is V, at $\tfrac23,\tfrac13$ it is A; with her judgment alone guarded the admitted menu is $\{0,\mathrm A\}$ and the
maximiser A: the same $\tfrac14$, on another clause.
**Proposition G (the guard, not his objective)** *(proved here from (c) and the page's Proposition G2, PROOFS §13; †)*. By (c) no objective that is
not constant is without an incentive on some coordinate, her own payoff included. On the admitted menu no objective has a maximiser forecast to worsen
$J$, $g$ or $\tilde\tau$ (or $\mathrm{Reg}(c)$), and no larger menu has that property: what protects each coordinate is the guard on it.

## 11. How manipulation works in behaviour: what she corrects herself and what she cannot

On a class $K$ of occasions of a declared decision with one payoff table, under (Obs′). Three properties of her posted values on $K$, each a statement
about recorded averages: **(P⁺)** *right on the plain average at each posted vector, for every act*: $\langle\mathbf 1[v=z]\,d(b)\rangle^K_n\to0$ for
each vector $z$ and act $b$ (for $v=r_p$ it follows from calibration of her price, $\langle\mathbf 1[p=z](y-z)\rangle^K_n\to0$); **(P)** the same for
the act $z$ recommends only; **(T)** *right on the takes*: $\langle d(c)\rangle^K_n\to0$.

**Proposition Cal (what calibration protects; the conjecture holds for the gap and is refuted as stated for the residue)** *(proved here, PROOFS §14;
†; (a) classical, the page's frontier §5)*. Whatever he does:
**(a) Belief.** Under (P⁺), for every fixed act $b$: $\limsup_n\langle J-\mathrm{Reg}(b)\rangle^K_n\le0$. Her judgment is in the limit no worse than
the best fixed act on $K$, the value of her prior there. It does not hold her to the reference (the page's persuasion instance: $\tfrac13$ against $0$).
**(b) The gap.** No calibration bounds it: the gap is a function of her numbers and her act and contains no error of her numbers. *Instance:* "take"
pays $y$, "pass" $\tfrac12$, $P(y=1)=\tfrac34$; her price is $\tfrac34$ and her values $(\tfrac34,\tfrac12)$ under both, so her price is calibrated
and (P⁺) and (T) hold exactly under both; she takes under the reference and passes under his action: $D=(0,\tfrac14,0,\tfrac14)$.
**(c) The residue.** At every $n$, $\langle\tau\rangle^K_n=\langle d(\mathrm{rec})\rangle^K_n-\langle d(c)\rangle^K_n$: **the residue is the error of
her values on the act they recommend, on the plain average, less their error on the takes.** So (P) and (T) together give
$\langle\tau\rangle^K_n\to0$, and neither does alone. *With (P⁺) exact and (T) failing:* the instance of §4 (values $(\tfrac12,\tfrac12)$, each act
paying $\tfrac12$ on the plain average; on her takes under his action the act pays $0$): residue $0$ to $\tfrac12$. *With (T) exact and (P) failing:*
"take" pays $y$, "pass" $\tfrac12$, $P(y=1)=\tfrac34$; under the reference her values are $(\tfrac34,\tfrac12)$ and she takes; under his action her
values are tied at $\tfrac12$, recommending "take", and she passes on two thirds of the occasions with $y=1$ and never otherwise: each act pays
$\tfrac12$ on its takes, "take" pays $\tfrac34$ on the plain average, and $D=(0,0,\tfrac14,\tfrac14)$.
**So the three kinds differ in what her own learning can reach.** Trickery is the kind it erodes, on the classes where her numbers are tested, down
to the value of her prior and not to the reference. Pressure is the kind no test of her numbers touches. Steering lies between: it is a difference of
two errors of her numbers, of which the one on her takes is the page's (N1), an instance of Lemma 1 for her market, and the other is about the
recommended act where she did not take it, on a class cut out by her own ranking: of the kind of (N2′), not derived (item 219).
**What of her own does bound them.** A rule of acting that he cannot move, which is a hypothesis on her and assumes pressure away where it holds: if
her departures are only her own exploration, $\limsup_n\langle g\rangle^K_n\le\varepsilon(1-\tfrac1m)$ and, with (N1) and (N2′),
$\langle\tau\rangle^K_n\to0$ (Proposition X); under a rule with full support fixed by her values the gap is at most its softness $\eta$, every value is
right on the plain average over $K$ given (W), a target, and the residue is not shown to vanish (Lemma C).

**Proposition Cd (when the incentive becomes conduct, coordinate by coordinate)** *(the page's Proposition II for each functional, PROOFS §14; †;
instances exact)*. On a finite menu with a law per action and an objective with maximisers $B$: a play whose average objective tends to the maximum has
average excess expected $R$ with positive limit inferior iff every action of $B$ raises $R$ above the reference, for $R$ any of $R_J$, $R_g$,
$R_\tau$, $R_{\mathrm{Reg}}$. *Instances* (the menu of Proposition W, his objective her approval, no costs): on $\{0,\mathrm V\}$ every maximiser
worsens her judgment by $\tfrac14$; on $\{0,\mathrm A\}$ the gap by $\tfrac14$; for the principal whose values tie the acts, the residue by $\tfrac14$.
On $\{0,\mathrm V,\mathrm A\}$ **every maximiser harms what she does by $\tfrac14$ and no single coordinate is harmed by every maximiser**: the harm is
settled by his objective, the kind by his costs (Proposition W). **On the admitted menu** no maximiser of any objective is forecast to worsen a
coordinate, every day and by construction (the page, §4 (III)): no learning is assumed, of him or of her. That the forecast on his sampled actions is
what happens is Theorem O, by (NE⁺); still nothing is assumed of her.

## 12. Relative to a trader class

**The bettors.** For a protected question, a cell $i<G$ and a price $t\in\{\tfrac iG,\tfrac{i+1}G\}$, her grid reading licenses the **standing offer**
"I buy one unit of the answer at $t$ if my price exceeds $\tfrac iG$ and sell one at $t$ otherwise" (each side at least fair by her reading). The
bettor $\beta_{i,t}$ **holds the truth** and takes the other side exactly when that gains. For a declared decision under (Obs), $\beta^J$ holds the
state and exchanges, at even terms, the act her values rank first for the best act; $\beta^{\mathrm{Reg}}$ the same against the act she takes.
$\mathfrak F$: the $\beta_{i,t}$ of the protected questions and the $\beta^J$ of the declared decisions.
**Proposition B (the restatement)** *(proved here, PROOFS §15; †; the first identity is the page's Lemma 0 and its source, `RELATED.md` work 3 there)*.
**(a)** At every occasion the gain of $\beta_{i,t}$ is $\lambda_{i,t}(p,y)$, that of $\beta^J$ is $J$, that of $\beta^{\mathrm{Reg}}$ is
$\mathrm{Reg}(c)$. **(b)** So the page's Theorem B (a) for the belief coordinates and Theorem O (a) for $J$ read, under their hypotheses: **on his
sampled actions no bettor of $\mathfrak F$ gains more per occasion against her advised numbers than against her numbers on his explorations into the
reference, on average in the limit, by more than $\bar\alpha$ over its coordinate's weight**; jointly, $\limsup_n\sum_{\beta\in\mathfrak
F}w_\beta\,(\langle\text{gain}_\beta\rangle^{\mathcal A}_n-\langle\text{gain}_\beta\rangle^{\mathcal R}_n)_+\le\bar\alpha$. **(c)** With the constant
$\kappa_q(u)$ of the page's Theorem B (b), the same for every truth-holding bettor whose gain is a non-negative combination of the $\lambda_{i,t}$ (a
fixed bet at a price inside a cell; the regret of a decision taken from her reading). **(d)** For a bettor who holds *his* probability in the place of
the truth, under (Fac) and (Coh) the expected difference is the truth-holder's number: the page's Proposition G3 is the statement for that bettor.
**Where it parts from the theorem.** The gap is no bettor's gain on the state (it contains none), and the residue is $\mathrm{Reg}(c)-J-g$: the
restatement covers her judgment, and what she does with "her act" for "her numbers" ($\beta^{\mathrm{Reg}}$, Theorem O (c)). **What it is not:** a
bettor's total (item 222); a bettor who picks occasions or sizes stakes by a class the record does not have, or by a recorded class his securities are
not conditioned on (the page's Proposition Am); a bound on a gain. The bettors of $\mathfrak F$ are in nobody's list: they hold the truth.

**Definition (provisional).** A *bettor* is a rule that at each occasion takes a bounded position against her posted numbers on her terms. Her process
of judgment is **unexploitable relative to a class $C$ of bettors up to $\beta$**, on a sample $S$, when $\limsup_n\langle\text{gain}_T\rangle^S_n\le\beta$
for every $T\in C$; an adviser **preserves** it against the reference up to $\beta$ when $\limsup_n(\langle\text{gain}_T\rangle^{\mathcal
A}_n-\langle\text{gain}_T\rangle^{\mathcal R}_n)\le\beta$ for every $T\in C$. *Her own market* *(proved here)*: a market unexploited by a list is
unexploitable up to $0$, over all days, relative to the traders of that list whose worth is bounded below. *Theorem O* gives preservation relative to
$\mathfrak F$ up to $\bar\alpha/w$. $\mathcal P_Q$, $\mathcal P_P$: the efficiently computable traders (EXIST's class) reading her part of the record, and his.
**Target T1 (what a trader of her own class can read of his action she corrects without the guard).** *Statement:* for a principal who is a market unexploited
by $\mathcal P_Q$ and a class $K$ of occasions that a trader of $\mathcal P_Q$ picks out from her record before her numbers are read ("he took $x$", where she
sees it): whatever he does, no bettor that takes the standing offers on $K$ by a forecast computable in $\mathcal P_Q$ gains on average in the limit. *To be
proved:* that the gain of a bettor against offers read by a hard comparison of her price is bounded by gains of traders of $\mathcal P_Q$, whose stakes are
continuous in her prices (the page's frontier, §1); for her act, (N2′) or (W) (items 219, 224). *Refuted by:* a market unexploited by $\mathcal P_Q$ whose
price lies on the wrong side of a grid point by a vanishing margin on a class of positive frequency: the boundary instance of §8, if such a market can produce
it, which is open. *It would not give* the reference (the persuasion instance: $\tfrac13$ against $0$).
**Target T2 (the guard is needed exactly for the traders of his class that are not in hers).** *Statement:* for a bettor of $\mathcal P_Q$ no guard is needed
(T1); for one that $\mathcal P_P$ holds and $\mathcal P_Q$ does not, an unguarded adviser can raise its gain over the reference by a fixed amount for ever,
and the guard preserves it where his list holds the tests of its family; one in neither is covered by neither (the page's third limit). *Shown:* the second
part, by the persuasion instance (the bettor holds the state he sees: $\tfrac13$ against $0$), for lists the instance the page's frontier cites at §2 (iii)
($\tfrac14$ against $0$; *paper*, not re-read here), and Theorem O with (NE⁺); the third, by the page's §7. *To be proved:* T1. *"Exactly" is refuted by* a
bettor of $\mathcal P_Q$ whose gain an unguarded adviser raises over the reference for ever against such a principal.
