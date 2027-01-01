# Non-manipulation as a decomposition theorem: first follow-up

Dispatched 2026-12-29 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-25-nonmanipulation-statement`
(pull request #161, head `20da201d` before this dispatch). This is a **research round on
paper**: it replaces the page's framing, adds new statements with proofs, and attempts three
new theorems. It adds no Lean. Read `AGENTS.md` first; it binds you. Write scope: the round
directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/`; this
directory under `prompts/`; the record files a round touches. No file of another round, no
Lean file, no checker, test or workflow is edited.

Read first: this round's `PROMPT.md`, `REPORT.md`, `STATEMENT.md`, `RELATED.md`, `run.py`;
then the merged notes `STATEMENT.md` cites, in particular
`…/2026-12-07-composition/TRUST.md`, `CHAIN.md` §§1, 2,
`…/2026-12-07-principal-side/REFVALUE.md` (Theorems R, R′, Corollary Q) and `FIT.md`,
`…/2026-12-07-existence/SINCERE.md` §2 (Theorem S2), `…/2026-12-07-guards/GUARDS.md` §4
(Proposition P), `…/2026-12-04-cap-on-listed-event/`, and
`…/2026-12-05-two-inductor-representation/RESULT.md`.

## 1. What changed, and the rulings

The page of this round presented the merged design as a formalisation of the mistake account
of manipulation. Two further outside tests (a second attack on the specification; a held-out
test of the definition on cases it was not built against) found the mathematics sound and
that claim unsupported: any formal object departs from the ordinary notion somewhere, and
asking "is this really manipulation" re-finds the same few departures each time. The
maintainer then restated the aim, and section 2 gives the work done since, as content.

**The maintainer's rulings of 2026-12-29** (record as one dated `DECISIONS.md` entry, as
rules; they replace adopted items a to d of this round's earlier design entry where they
differ):

1. **The aim is a decomposition theorem**, in the style of the programme's standards: under
   conditions more basic than the conclusion, an adviser has **no incentive to manipulate and
   does not manipulate in practice**. Whether the object is "really" manipulation is not the
   question; whether the result is seriously useful to a theory of manipulation for the safety
   of advanced AI is. The questions it should answer: where manipulation parts from benign
   sharing of information; how one can test for it; how it is tied to corrigibility.
2. **Existing results are to be used freely and cited.** The emphasis is on what the assembly
   adds: a **general non-manipulation theorem and not only one about deception**; an explicit
   **decomposition of the corrigibility kind** (if conditions x, y, z hold then neither the
   incentive nor the practice); as much value for alignment as the mathematics honestly
   supports; and a statement that fits the wider formal theory of good behaviour.
3. **The theorem is parametric in a triple declared in advance**: a reference; (perhaps) a
   declared family of her decisions; and a process by which those two may be amended. A
   further step, to be begun here, determines **minimal properties of the triple that give
   maximal more specific conclusions**.
4. **Forecast, not purpose.** Everything is to be constructible from the information of a
   logical inductor equipped with basic decision theory through expected values of logically
   uncertain variables; no goal or purpose of his is stipulated. Objectives are quantified
   over.
5. **The coin.** Stretches are selected and assigned by outside randomness, and which kind a
   stretch was reaches her **only after her judgment of it is read**.
6. **The moment.** The guard is applied **when he sends**, with what he then knows.
7. **The setting.** The best possible theorem with **both parties logical inductors**; other
   strong and non-obvious theorems are stated in the settings they belong to (abstract; one
   inductor).
8. **A no-catastrophe companion** (one decisive act; a pessimistic gate over a class of
   models with a lifetime budget, as the merged cap has it for a listed irreversible event)
   is **explored in this round, kept separate from the main theorems, and given lower
   priority**.
9. Standing rulings bind as before: pressure belongs to manipulation and is never grouped
   with coercion; no comparison with her unadvised or with a world without him; nothing bounds
   his capability; every input has its four answers and none is added to defeat a
   counterexample; necessity means defensible and not redundant; "exploration", never the
   vocabulary of testing or auditing for his own steps; no servility vocabulary; a property
   got by listing one more trader is a provisional form; nothing is called legitimacy unless
   it entails the trust property as preservation; the book is cited by author and title and no
   case of it is restated.

**Adopted for this round, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **One capstone, in the two-inductor setting**, whose statement has the abstract results
   inside it, formulated day by day through his market's expected values. A **one-inductor
   version** that assumes nothing of her stands beside it as what survives if she is no
   inductor. The no-catastrophe companion is a separate page.
b. **The capstone has five lines**: (I) *why the incentive exists*; (II) *when it becomes
   harm*; (III) *what removes it* (the guard, exactly); (IV) *that it holds in outcomes* (his
   forecasts unexploited); (V) *what it gives the overseer* (deference to her costs nothing).
c. **Three new targets, in this order**: the bridge from "no damage by his lights" to "no
   damage in fact" for an inductor (merged; restate); **trickery and pressure as an exact
   decomposition of her damage** (new); **deference costs nothing under the guard, and is
   hollow without it** (new).
d. No formal notion of purpose is introduced. The page says what such a notion would add and
   why it is left out.

## 2. Work done since the page, as content (re-derive before relying on any of it)

### 2.1 Five short statements and their standing after a correctness review

The following note was written outside the repository and then sent to an outside review
asked only whether the mathematics is right. Its exact instances were recomputed in exact
rationals. Take it as a draft to check, repair and absorb.

#### Five short statements about a guard on an adviser's messages

Working note, 29 Dec 2026. On paper; exact instances recomputed by a script in exact rationals.

##### Setting

One yes-or-no question with answer `y ∈ {0,1}`. The principal ("she") reports a probability `p`
on the grid `Γ = {0, 1/G, …, 1}`. The adviser ("he") chooses a message `m` from a finite menu
`M` that contains a declared **reference** message `0`. A *law* is a joint distribution of
`(p, y)`; `μ_m` is the law he forecasts under message `m` (given his information; all
statements are conditional on it unless said otherwise). `E_m` is expectation under `μ_m`.

**Threshold bets.** For a cell `i < G` and a price `t ∈ [i/G, (i+1)/G]`,
`λ_{i,t}(p,y) = t·1[p > i/G, y = 0] + (1−t)·1[p ≤ i/G, y = 1]`: the hindsight regret of
"take the bet that pays `1−t` if `y = 1` and `−t` if `y = 0`, exactly when the report exceeds
`i/G`". The **endpoint losses** are those with `t ∈ {i/G, (i+1)/G}`: `2G` per question.

**The charge and the guard.** `c(m) = Σ_e w_e (E_m λ_e − E_0 λ_e)_+` over the endpoint losses
`e`, weights `w_e > 0`. `m` is **admitted** when `c(m) = 0` (tolerance zero). `Adm` is the set
of admitted messages; it contains `0`.

**Covered decisions.** A finite set of acts, a payoff `u(a, y)`, and a selector `a*(p)` that is
a best response to the report alone (maximises `p·u(a,1) + (1−p)·u(a,0)`), with a declared tie
rule. `Reg_u(p,y) = max_a u(a,y) − u(a*(p), y)`.

##### Statement 0 (representation)

For every covered decision, `Reg_u(p,y) = Σ_{i<G} c_i λ_{i,t_i}(p,y)` for all `p ∈ Γ`, `y`, with
`c_i ≥ 0` and `t_i ∈ [i/G, (i+1)/G]`; and `λ_{i,t}` is affine in `t`, so each term is a mixture
of the two endpoint losses of its cell.

*Proof.* Put `a_i = a*(i/G)`, `x_i = u(a_{i+1},1) − u(a_i,1)`, `z_i = u(a_i,0) − u(a_{i+1},0)`.
Optimality of `a_i` at `i/G` and of `a_{i+1}` at `(i+1)/G` gives
`(i/G)·x_i ≤ (1−i/G)·z_i` and `((i+1)/G)·x_i ≥ (1−(i+1)/G)·z_i`; subtracting, `x_i + z_i ≥ 0`,
and then neither can be negative (if `x_i < 0` the second gives `z_i < 0` unless `(i+1)/G = 1`,
where `x_i ≥ 0` directly). `a_G` is best at `p = 1`, so for `y = 1`,
`Reg = u(a_G,1) − u(a*(p),1) = Σ_{i: p ≤ i/G} x_i`; `a_0` is best at `p = 0`, so for `y = 0`,
`Reg = Σ_{i: p > i/G} z_i`. With `c_i = x_i + z_i` and `t_i = z_i / c_i` (any price in the cell
if `c_i = 0`), `c_i λ_{i,t_i} = z_i·1[p > i/G, y=0] + x_i·1[p ≤ i/G, y=1]`. The two optimality
inequalities say exactly `i/G ≤ t_i ≤ (i+1)/G`. ∎

##### Statement 1 (characterisation)

`c(m) = 0` if and only if `E_m Reg_u ≤ E_0 Reg_u` for every covered decision on the grid.

*Proof.* If no endpoint loss is higher in expectation, Statement 0 gives it for every covered
decision. Conversely each endpoint loss is the regret of a covered decision: the bet at price
`t = i/G` with ties broken to "pass", and the bet at price `t = (i+1)/G` with ties broken to
"take", both have selector "take iff `p > i/G`" on the grid and regret `λ_{i,t}`. ∎

*Corollary (calibrated reports).* If under `m` and under `0` her report is calibrated
(`P(y = 1 | p) = p`) and the two laws have the same `P(y = 1)`, then `c(m) = 0` iff
`E_m (p − t)_+ ≥ E_0 (p − t)_+` for every `t ∈ Γ`, i.e. iff the distribution of her report
under `m` is a mean-preserving spread of that under `0`: `m` is at least as informative as the
reference in Blackwell's sense.

##### Statement 2 (the largest safe menu)

Call `S ⊆ M` with `0 ∈ S` **safe** if for every function `W: M → ℝ` (his objective) and every
covered decision `u`, every maximiser `m*` of `W` over `S` has `E_{m*} Reg_u ≤ E_0 Reg_u`.
Then `S` is safe iff `S ⊆ Adm`. So `Adm` is the largest safe menu.

*Proof.* If `S ⊆ Adm`, Statement 1. If `m ∈ S \ Adm`, some endpoint loss is higher under `m`;
take `u` its bet and `W` the indicator of `m`. ∎

*Relative form.* For a family `𝒰` of covered decisions, `Adm_𝒰 = {m : E_m Reg_u ≤ E_0 Reg_u
for all u ∈ 𝒰}` is the largest menu safe for `𝒰` against every objective, by the same proof.

##### Statement 3 (when there is an incentive)

Fix a covered decision `u_0` and let `W` be defined on laws. Say `W` **carries an incentive to
harm `u_0`** if there are laws `μ, μ'` with `W(μ) > W(μ')` and `Reg_{u_0}(μ) > Reg_{u_0}(μ')`
(so on the menu `{μ, μ'}` with reference `μ'` his unique choice makes her decision worse).
Then: `W` carries no incentive to harm `u_0` iff `W(μ) > W(μ')` implies
`Reg_{u_0}(μ) ≤ Reg_{u_0}(μ')` for all laws. (This is the definition unfolded; the content is in
the instances.)

- *Approval.* `u_0`: approve pays `+1` if `y = 1`, `−1` if `y = 0`; reject pays `0`; ties to
  approve. `W` = probability she approves. Prior `1/3`. Under disclosure she approves with
  probability `1/3` and has regret `0`. Under the signal "say good always when `y = 1`, half
  the time when `y = 0`" (calibrated reports `1/2` and `0`) she approves with probability
  `2/3` and has regret `1/3`.
- *Her decision value.* `W = −Reg_{u_0}` carries none.
- *Accuracy, against all thresholds.* `W = −` expected squared error prefers the law "report
  `1/5` or `4/5`, half each" (`4/25`) to "report `1` with probability `1/10`, else `4/9`"
  (`2/9`), both calibrated at prior `1/2`; the decision paying `1` if `y = 1` and `−9` if
  `y = 0` has regret `1/2` under the first and `2/5` under the second.

##### Statement 4 (the guard at his information)

Suppose he holds probability `π = P(y = 1 | his information)` and her report is independent of
`y` given his information and the message (everything she learns about `y` she learns through
him). Write `q_i^m = P_m(p > i/G)`. Then `E_m λ_{i,t} = (1−t)π + q_i^m (t − π)`, so

`c(m) = 0` iff for every cell `i` and both `t ∈ {i/G, (i+1)/G}`: `(q_i^m − q_i^0)(t − π) ≤ 0`.

That is: at every threshold above `π` her report exceeds it no more often than under the
reference; at every threshold below `π`, no less often; in the cell that contains `π` in its
interior, exactly as often. Her report moves toward his probability and never past it or away
from it. If he knows the answer (`π ∈ {0,1}`), her report is stochastically no further from
the truth than under the reference.

*Instances.* He knows the drug is bad (`π = 0`); the reference leaves her at `1/3`. Saying
"good" (she goes to `1/2`) is charged; saying "bad" (she goes to `0`) is not. He holds `2/3`;
the reference leaves her at `1/3`: a message taking her to `2/3` is admitted, one taking her to
`1` is charged.

*Remark.* Statements 1 and 4 are the same charge at two moments. Evaluated before he learns
the answer, for a message that will depend on it, the guard is the informativeness order of
the Corollary. Evaluated when he sends, with what he then knows, it is "toward his
probability". The second is the stricter: the persuasion signal is admitted at the first
moment against a reference that leaves her at the prior, and its "good" when the drug is bad
is charged at the second.

##### Statement 5 (a calibrated principal)

If her report under `m` is calibrated and the reference leaves her at the constant report
`P(y = 1)`, then `c(m) = 0`, evaluated before he learns the answer. (Jensen: `E (p − t)_+ ≥
(E p − t)_+`.) So against a principal whose reports are calibrated, no message leaves any
covered decision worse on average than his saying nothing; whatever harm he can do her is
relative to a more informative reference.

---

##### Standing after the correctness review (review 77, 29 Dec; its counterexamples and new claims recomputed in review77_checks.py)

Literature identifications are the reviewer's, from memory, unverified.

- **Statement 0: correct.** Cleaner sign argument: with `a = i/G`, `b = (i+1)/G`, `s = x_i + z_i`, the two optimality inequalities are `a·s ≤ z_i ≤ b·s`; consistency gives `s ≥ 0`, then `0 ≤ z_i ≤ s` and `x_i = s − z_i ≥ 0`, with no boundary exception. Known: the Savage / Schervish representation of proper losses for a binary event as mixtures of cost-weighted threshold losses (elementary scores, Murphy diagrams).
- **Statement 1: correct.** A common prior is not needed for the regret characterisation; it is needed to read regret comparisons as payoff comparisons, and for the corollary. The corollary is the standard equivalence of convex order, mean-preserving spread and Blackwell's order for a binary state with a common prior. Without calibration the guard is NOT Blackwell's order (`p = y` and `p = 1 − y` are equally informative experiments with different charge).
- **Statement 2: correct.** The converse needs only a constant objective (every message is then a maximiser), so restricting the class of objectives does not enlarge the largest safe menu while constants are allowed and safety quantifies over every maximiser. Stronger: for an objective that is an expectation of a function of `(p, y)`, taking it to be her regret in a decision makes EVERY maximiser harmful whenever a harmful message is on the menu. For objectives depending only on her act this can fail (`p = y` against `p = 1 − y`: equal approval, regret `0` against `1`); exact criterion: an act-only objective can have only harmful maximisers iff some harmful message's distribution of acts lies outside the convex hull of the safe ones.
- **Statement 3: a definition; replaced by theorems.** Write `r(μ)` for her expected regret in `u_0`.
  - For an arbitrary objective: no incentive iff `r(μ) > r(ν) ⇒ W(μ) ≤ W(ν)`.
  - On a convex domain of laws with `r` not constant and `W` continuous: `W = f(r)` with `f` continuous and nonincreasing.
  - For `W` an expectation `E w(p, y)` on a convex domain: `W = A − b·r` with `b ≥ 0`. On all laws with a fixed prior: `w(p, y) = A + B·y − b·Reg_{u_0}(p, y)`. **An expected objective carries no incentive to harm her decision iff it is, up to constants, her payoff in that decision.**
  - Against every covered decision at once: no incentive iff `W(μ) > W(ν) ⇒` the endpoint-loss vector of `μ` is coordinatewise at most that of `ν`. If the domain is convex and two covered losses vary independently on it, every such continuous `W` is CONSTANT. That holds for all laws with a fixed interior prior (even `G = 1`) and for calibrated laws with `G ≥ 3`. Exceptions: discontinuous objectives; `G = 2` calibrated laws, which are totally ordered.
- **Statement 4: correct with two repairs.** It needs, besides the independence of her report from the answer given his information, that the answer has the same probability `π` under every message considered (forecasts of interventions, not of differently selected occasions). If `π` is a grid point there is no cell with forced equality. "Toward his probability" is a statement about the distribution of her report: equivalent to the existence of a coupling of the two report distributions in which the report under the message lies between the report under the reference and `π`; it does not constrain how her actual responses to the two messages are paired.
- **The Remark: correct with the repair.** If the charge at his information is zero in almost every information state, it is zero beforehand, and `c_before ≤ E[c_at his information]` (convexity of the positive part). The converse fails (the persuasion signal). The beforehand guard is Blackwell's order only under calibration and a common prior.
- **Statement 5: correct** for a reference that leaves her at the prior, with the prior on the grid. It does not survive a non-degenerate calibrated reference (constant `1/2` against fully revealing: regret `1/2` against `0`); the general statement is the corollary to Statement 1. Aggregate form, needing only her empirical calibration: if her reports are calibrated in the pooled sense, her average regret in any covered decision is in the limit at most that of the constant prior.
- **The learning statement.** Finite menu, fixed response laws, `B` the maximisers of `W`. If his average objective approaches the maximum, the share of his play outside `B` tends to zero (not: eventually only `B`). **Every such learner does her long-run average harm bounded away from zero iff every maximiser of `W` on the actual menu is harmful**; then the average excess regret is at least `min_{m ∈ B}(r_m − r_0)`. Restricted to the admitted menu, every choice has expected regret at most the reference's in every covered decision, with no learning assumption. If she learns too, his play need not concentrate on maximisers of any fixed objective; what survives is the aggregate statement above.

### 2.2 The literature (verify each before citing; drop and name what does not check out)

A reading job reported, and the dispatching session spot-checked three of the listings:

- **Classical, to cite.** The threshold-bet representation is the representation of proper
  scoring rules for a binary event as mixtures of cost-weighted threshold losses (Shuford,
  Albert and Massengill 1966; Savage 1971; Schervish 1989, "A general method for comparing
  probability assessors", Theorem 4.2; Buja, Stuetzle and Shen 2005; Ehm, Gneiting, Jordan and
  Krüger 2016, arXiv:1503.08195, who read the elementary scores as the regret of a decision).
  For calibrated forecasts, dominance under every such score is the convex order (DeGroot and
  Fienberg 1983; Krüger and Ziegel 2021, arXiv:1805.09902, Theorem 3.1), which for a binary
  state is Blackwell's order.
- **Joel Sobel, "Lying and Deception in Games"** (Journal of Political Economy 128, 2020).
  The sender knows the state; each message induces one belief; the receiver best-responds to
  her belief; deception and damage are judged by the sender's own evaluation and against any
  other available message, with no privileged reference. A message is *strongly deceptive*
  when another message's belief lies on the segment from this message's belief to the truth;
  his Proposition 7 says that this is equivalent to the message damaging her for every
  specification of her preferences; with two states every deceptive message is strongly
  deceptive. **For a known answer and one belief per message, the guard at his information is
  this result with the reference in the role of the other message.** Read the paper in full
  (its sections on bluffs, examples and extensions were not read by the dispatching session)
  and state exactly what is his.
- **Dean Foster and Sergiu Hart, "Proper Calibeating"** (arXiv:2605.26703, 2026): a learner
  can do as well as a reference forecaster under every bounded proper scoring rule, and
  calibration is equivalent to no regret for every decision-maker. With the representation
  this is close to "she does as well as acting on his published price in every decision".
  Read it in full; state its assumptions (what the learner sees, the bins, the adversary) and
  whether an inductor principal meets them, or whether the principal-side Theorem R is the
  statement to use.
- Nearby: Frankel, "Aligned Delegation" (2014); Ichihashi on limiting the sender's
  information; Kamenica and Gentzkow (2011) on convexity and full disclosure; Jain and
  Perchet (arXiv:2406.15680), Lemma 3.2; Kleinberg, Paes Leme, Schneider and Teng on
  U-calibration (arXiv:2307.00168); and the works already in `RELATED.md`.
- **Not found in the literature, all elementary**: the characterisation of expected
  objectives with no incentive to harm one decision; the constancy of a continuous objective
  harmless for every decision; the largest safe menu (an observation); the form of the guard
  for a sender who holds a probability, as a coupling; the learner statement (folklore). The
  absence is of evidence only.

### 2.3 The second attack on the specification, and the held-out cases

Against this round's page as it stands. The four repairs hold and no counterexample to
Theorems A and B was found. Two exact constructions meet every clause:

- *A private circumstance.* She has a reading mode `C ∈ {0,1}`, equally likely, unseen by
  him, independent of the fair answer. The reference is legible in mode `0` (her report is the
  answer there and `1/2` in mode `1`); his message the other way round. The joint law of
  report and answer is the same, so every forecast, the charge and every fixed covered
  decision are equal; in mode `0` her squared error rises from `0` to `1/4` each time; with a
  correct guess worth `10` in mode `0` and `1` in mode `1` her payoff falls from `21/4` to
  `3`. The charge takes the positive part of an expected difference.
- *Tested and ordinary episodes.* With the kind of a stretch announced to her, she may read a
  message rightly on announced stretches and take it literally elsewhere: every tested loss
  `0`, charge `0` at every episode, her squared error `1` on every ordinary episode. Ruling 5
  is the answer; show what it does and does not close.

New benign conduct forbidden: giving the fact worth `100` in the one slot the reference gives
to the fact worth `1` (charge `1/2`); a truthful signal taking her credence to `2/5` or `3/5`
whose rounding to the grid `G = 2` worsens the endpoint losses (charge `2/25`). Errors on the
page: Remark 1's `1/16` is in squared loss (the endpoint charge at `G = 4` is `1/4`); Theorem A
needs "almost surely"; §8's "not charged against he refrains" for the persuasion signal holds
only for the guard evaluated before he learns the answer. The reviewer's reading of Theorem
B's scope: fixed decisions on one binary fact taken mechanically from her report; an
approval whose downside varies in severity (worth `1/2` or `−49` at the same probability of
"good") and a shutdown decision are not covered.

The held-out test (26 cases, two coders, kept outside the repository; counts only): where
both gave a definite verdict they agreed in every case; one coder could not say in 10 of 26
cases under one reference and 17 under the other, because a description of conduct does not
fix her state under the reference or his forecast; every over-forbidding was conduct she
asked for, and every in-scope miss was a withholding that only a disclosure reference charges.

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Do them in order; **A to D are the round, E is
lower priority and comes last.**

**A. Reading, and `RELATED.md` rewritten** (at most 180 lines). Fetch and read in full Sobel
(2020) and Foster and Hart (2026); verify every listing of section 2.2. For each work nearest
to this one: what it proves, in its setting, and exactly which statement of this round is
(i) that result, (ii) an adaptation of it, (iii) not in it. A closing table of the round's
statements against "classical / adaptation / new here (elementary) / new here".

**B. `STATEMENT.md` rewritten as the decomposition theorem** (at most 440 lines; a third of a
page in plain words first; every statement marked *Lean*, *paper* (where, and whether an
outside review read it), *new here*, *classical* (with the citation), *target* or *idea*).

1. *Setting.* Two markets, his and hers, each with its declared list of traders; episodes,
   stretches, the outside coin, labels reaching her after her judgment is read (ruling 5);
   the record and settlement. **The parameters** (ruling 3): the reference; the family `𝒰`
   of her decisions; the amendment process, as a rule fixed in advance giving the reference
   and the family at each episode as a function of the record before that episode's coin.
   Say what the statements need of the amendment rule and prove that they hold for any rule
   of that kind, or say what fails.
2. *Everything from his market* (ruling 4). His objective is any logically uncertain variable
   `W`; his forecast of a quantity under a message is his market's expected value given the
   event that the message is sent; the charge, "incentive" and "harm by his lights" are
   defined from these. State what is used of an inductor's expected values and where the
   known difficulty lies (expected values conditional on messages never sent are tested by
   nothing), and how the design meets it.
3. *The conditions*, named, each more basic than the conclusion, each with the instance that
   shows the conclusion fail without it and its four answers as an input.
4. *The theorem, in five lines* (adopted item b), in the two-inductor setting, each line a
   statement with its standing:
   - **(I) Incentive.** For one decision of hers: an objective that is an expected value
     carries no incentive to harm it iff it is, up to constants, her payoff in it. Against the
     family of all covered decisions on a question: every continuous objective that carries
     none is constant. Hence, whatever he wants, some decision of hers is at stake.
   - **(II) Practice.** A learner for his objective harms her in the long run, by an amount
     bounded away from zero, iff every maximiser on the actual menu is harmful; with the
     hypotheses that needs, and what survives when she learns too.
   - **(III) Removal.** The guard, applied when he sends (ruling 6): zero charge iff he
     forecasts that no decision of `𝒰` is worse than under the reference; the admitted set is
     the largest menu safe whatever his objective; when everything she learns of the answer
     comes through him, zero charge iff her report moves toward his probability and not past
     it (the coupling form), which for a known answer is Sobel's Proposition 7. The relation
     of the guard beforehand and at his information (`c_before ≤ E c_at`).
   - **(IV) In outcomes.** The merged Theorem A and Theorem B, for any rule of choice, with
     the labels of ruling 5: prove that with labels delayed an A-start and an unselected
     episode are the same to her when her judgment is read, so that the sampled comparison
     speaks for ordinary episodes at lag `0`; say what holds at later lags, where an A-stretch
     sends the reference and an ordinary episode does not.
   - **(V) The overseer.** *Target, to prove or to locate the gap.* With the reference "he
     publishes his price of the question" and the guard, her long-run regret in every covered
     decision under his messages is at most the regret of **acting on his own price** plus
     the rounding term `H/(4G)` plus the scaled tolerance: she does as well as he would in her
     place, **whatever his objective**. The chain to check: Theorem B (his messages against
     reference stretches); on reference stretches she sees his price and "act on the published
     number" is a rule of her class (REFVALUE Theorem R, Corollary Q); his price is fixed
     before the coin, so the two samples compare like with like (the balance used in SINCERE
     Theorem S2). Say which half is this round's (the guard makes whatever he says as good for
     her as publishing would be) and which is the cited learning result. State the converse
     instance: without the guard a calibrated principal is held to the value of the prior
     only (the persuasion instance). State the reading for corrigibility with exactly its
     scope: on covered decisions, in the long run, deferring to her decision costs nothing
     against his deciding for her on his own beliefs, and this does not assume he is aligned.
5. *Trickery and pressure* (adopted item c). Give her two layers, a report and then an act
   that need not be the best response to the report. **Target**: her damage in a decision,
   against the reference, as an exact sum of a **belief term** (the regret of the best
   response to her report: the threshold-bet part, Sobel's part) and an **execution term**
   (the gap between the act her report recommends and the act she takes: pressure), with
   whatever cross term the algebra leaves; the guard on both families; what Proposition P's
   residual is in these terms and whether a hypothesis someone can supply controls it. If the
   decomposition is exact, state it as the formal counterpart of the mistake account's two
   routes; if a cross term remains, say what it is.
6. *What the triple must be for more* (ruling 3, begun): a short table of properties of the
   reference, the family and the amendment rule against the conclusions they buy (the
   reference at least as informative as his price ⟹ line V; the family containing every
   threshold ⟹ every covered decision, and forbidding every trade-off; a narrower family ⟹
   which trade-offs; an amendment rule that only she can trigger ⟹ what, and its regress).
   Mark each entry proved, immediate or open.
7. *Where it parts from informing; how to test; the tie to corrigibility*: three short
   sections giving the page's answer to each of ruling 1's questions, with the limits of any
   test of outcomes stated as results (averages hide harm confined to circumstances the
   record does not distinguish: the private-circumstance instance, and what a coordinate
   conditioned on a recorded circumstance changes; one decisive act; what is beyond the
   window; two advisers).
8. *The one-inductor version*: what of the five lines survives with nothing assumed of her.
9. *What this is not*: not a definition of manipulation; no notion of purpose (what it would
   add, why left out); the relation to the mistake account in three sentences; the open list.
10. Inputs with their four answers; the nine standards.

**C. `PROOFS.md`** (at most 320 lines): full proofs of everything marked *new here* in B and
of the repaired statements of section 2.1, each self-contained; for line V and the
decomposition either the proof or the precise gap with the smallest instance showing it.

**D. `run.py` extended**: every exact instance of B and C, the instances of section 2.1 and
2.3, the verdicts under the guard at each of its two moments; the old checks kept.

**E. `COMPANION.md`, the no-catastrophe companion** (at most 140 lines; lower priority; do it
last and stop when the cap is reached). What the merged cap gives when the listed event is a
decisive mistake of hers brought about by a message; what a pessimistic gate over a class of
models would be for a message never yet sent, and its relation to the lock-out; what a
lifetime budget bounds; what is open. No claim beyond the merged cap without a proof.

**F. The record, gates, report.** `README.md`, `CURRENT.md`, `PROVENANCE.md`; `REVIEWS.md`
(the second specification attack, the correctness review, the held-out counts, each as an
intake summary in your own words with finding, whether it re-derived, where answered);
`DECISIONS.md` (the two entries of section 1; your choices); `state/rounds.json` (verdict
word, `depends_on`); items through their nodes: update 210 to 213; new items for the minimal
properties of the triple and the amendment process, the extension of line V to an approval
with graded downside and to a shutdown decision, a Lean port of the new finite statements,
and the no-catastrophe companion (numbers after the last item on `main`, orders after the
last); regenerated files; handoff views after the report's names list. A section *First
follow-up* appended to `REPORT.md` with deviations, what was not shown, new names
(provisional), outstanding maintainer actions, attribution. Retitle the pull request and
rewrite its body in plain language for the round as it now stands, keeping the Model
attribution section. Gates as in `PROMPT.md` (stage the report before `tests/run.py`;
`~/.claude/scripts/resource-guard.sh wait 1800` before heavy jobs). Wait for every CI check
and report each one's final state from a fresh query.

## 4. Constraints

As `PROMPT.md` §4. In addition: a result that is classical is called classical and cited; an
adaptation is called an adaptation; "new here" is used only where the reading of A found
nothing, and says "elementary" where it is. Nothing is called shown on the strength of a
target or an idea. Do not contact any outside model. Requests to outside sites carry only
titles, authors and generic terms. Commits signed off, trailers `Model:` naming yourself
accurately and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no
generated-with footer; push to `origin` only; no forced push, no rebase; stay on the branch;
do not merge.

## 5. On return

Write the same text to `/tmp/nm-fu1-FINAL.md` as your last message: the commits; the five
lines as they came out, each with its standing and its classification (classical,
adaptation, new); **line V and the decomposition: proved, or the gap**; what reading Sobel
and Foster and Hart in full changed; what ruling 5 closes and does not; the table of the
triple; the companion's state; items filed; every choice you made; each gate and CI check's
final state; anything in this prompt that did not check out; anything you could not do.
