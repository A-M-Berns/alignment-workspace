# Conduct window and her act, follow-up: the leakage is the harm. A two-sided theorem for an adviser who is a market, the cost of exploration, and the statement rewritten around it

Dispatched 2027-01-02 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2027-01-02-conduct-window-and-her-act`
(pull request #166, head `6ffaef37` before this dispatch, stacked on #165). **A research
follow-up: one theorem to prove or refute in both directions, with its Lean, and the
round's statement rewritten around what holds.** Read `AGENTS.md` first; it binds you.
Write scope as in `PROMPT.md` of this directory; this round's own files may be rewritten;
Lean additions go in a new file or at the end of `ConductWindow.lean` and change no
existing declaration.

Read first: this round's `STATEMENT.md`, `QUESTIONS.md`, `run.py` and Lean file; #165's
round beside it; the merged `WeightedBet.lean` (its header: the price-weighted called-off
lemma, `WNoExploit`, `wsum_le`, `subLin_up`, `subLin_down`, `MixedExplorer`),
`CalledOffLearner.lean`, and the existence results (`FirmOverTraders.exists_market`,
`exists_coupled_run`); items 230, 231, 233, 234.

## 1. What the maintainer asks

Rulings (one dated `DECISIONS.md` entry, as rules; every earlier ruling stands):

1. The theorem is to **use that he is a market no trader of a class K can exploit**, and
   not only that his forecasts are calibrated.
2. The definition is to be framed through **what a bettor could do against her**: his
   conduct is manipulative when it makes a decision of hers worse, by his own book
   (trickery, and pressure that changes her mind for a time) or by her own (she acts
   against a judgment she keeps). Both in the terms of the mistake account (Robert Noggle,
   *Manipulation: Its Nature, Mechanisms, and Moral Status*; by section only, as #165's
   `RELATED.md` gives them; no text, no case).
3. The target is **one strong overall theorem**, clearly a statement about manipulation,
   every hypothesis defensibly met, and whatever does no work cut.

## 2. What the dispatching session has

Ideas, small exact checks, a simulation, and one outside consultation that corrected four
of the session's claims. Nothing here is established; judge neutrally; a refutation with
its instance is a result.

**2.1 The bet.** A bettor offers her a bet on a claim at odds `t`; she buys one unit if her
price is above `t`, sells one if below, nothing at `t`. With her readings `p` before and `Q`
after his conduct, `d = Q − p`, his conditional price `X` on the cell that occurs,
`e = X − Q`: the change in her position's value by his book is
`Δ_t = (sgn(Q − t) − sgn(p − t))·(X − t)`.

**2.2 Static characterisation** (checked exactly). Some `t` has `Δ_t < 0` iff `d·e < 0`.
The worst is `inf_t Δ_t = −2|e|` when `d·e < 0`, approached at odds just inside `Q`, and
`0` otherwise. So the zero-tolerance guard of this round is: **no bet on the claim at any
odds is made worse by his book**; and the **leakage** `ℓ = 2|e|·1[d·e < 0]` is what the
worst bet loses. A positive tolerance admits worse bets (`p = 0`, `Q = 1/2`, `X = 1/4`,
`τ = 1/8`: at `t = 3/8`, `Δ = −1/4`). Her gain in squared-error score,
`2d(y − (p + Q)/2)`, is the uniform integral over `t` of the realised bet improvements; so
"ends no further from his price" is an average over bets, weaker than the strict form and
dependent on the weighting (other proper scores can rank a move that crosses `X`
differently: `X = 1/10`, `p = 3/10`, `Q = 1/1000`). The most a bettor with his book
expects to make against her at one price is `|q − X|`, which can fall while one bet gets
worse (`p = 0`, `X = 1/2`, `Q = 7/10`, `t = 3/5`): **so the strict condition is not to be
called "more exploitable"; say that no protected decision is made worse.** For several
claims, no bet on any combination is made worse iff her new book is on the segment from
her old book to his, which forbids honest disclosure about one of two claims
(`p = (1/2, 1/2)`, his `(1, 1)`, hers after `(1, 1/2)`, the bet on the difference at
`1/4`): the protected family is each claim alone and the choices she actually faces.

**2.3 The theorem to prove or refute: the leakage is the harm.** For a bettor choosing
odds `t_k` and a selection `w_k ∈ [0, 1]`, its gain from his conduct on occasion `k` is her
winnings acting on her before-price minus her winnings acting on her after-price,
`−w_k h_k (y_k − t_k)` with `h_k = sgn(Q_k − t_k) − sgn(p_k − t_k)`.
*Soundness.* For every admissible bettor and every `γ > 0` there is `C` with
`Σ_{k<n} gain_k ≤ Σ_{k<n} w_k ℓ_k + C + γ·Σ_{k<n} w_k|h_k|`.
*Completeness.* Some admissible bettor (it reads his price and the cell, selects the
occasions with `d·e < 0`, and bets at odds just inside her new price) has
`Σ_{k<n} gain_k ≥ Σ_{k<n} ℓ_k − C − γ n − (smoothing error)`.
Together: **the largest long-run gain any bettor of his class can make, in fact, from the
changes his conduct makes in her decisions is the leakage he himself records.** The
algebra: `gain = −w h (y − X) − w h (X − t)`; the second term is at most `w ℓ` (and, under
a guard with tolerance, at most `w|h|τ/|d|`; the factor two is sharp); the first is his
forecast error against a stake that is a function of the cell and of quantities the bettor
computes.
*What the outside consultation said this needs, to be settled and stated:* the bettor's
odds, selection and stake are fixed when the conditional contracts can be traded, or as
instructions contingent on the cell; `X` is the price of a tradable conditional ticket;
the bettor compiles into traders of the weighted called-off kind that his market is
assumed not to be exploited by (**the compilation is the content**: membership of the
bettor in K does not give membership of the derived traders); the sign comparisons are
discontinuous, so either the comparison is fixed on cells (a finite set of exact price
pairs, which also gives a least nonzero move) or it is smoothed with an explicit error;
the bound is normalised by the selected activity `Σ w|h|`, not by `n`; constants depend on
the bettor unless uniformity is proved; cells below the floor and days on which nothing
passes are charged explicitly; completeness also needs his prices of the cells to be
right on average where the statement is about what he forecasts before she responds.
*Both fail for a forecaster calibrated only overall* (exact): his price `1/2` on answers
`0, 1, 0, 1, …`, her `0 → 1/2`, the bettor at `1/4` selecting the zeros gains `1/2` each
time with no leakage; and her `1/2 → 1` exactly on the ones against his constant `1/2`:
leakage `1` a move, and the bettor against her move loses.
*A simulation by the session* (floating point; a learner whose prices are empirical
frequencies per feature, signal, cell and conduct; her rule arbitrary): recorded leakage
and the attaining bettor's realised gain agreed per occasion (`0.935` against `0.936`
unguarded; `0.0346` against `0.0348` guarded).

**2.4 Exploration.** In the same simulation a guarded learner with no exploration was
silent on every occasion: a conduct never taken has a menu nothing tests, so nothing
shows it safe. With exploration at rate `ρ` he became useful (her squared error improved
off the exploration occasions) and **all the remaining leakage was on the exploration
occasions** (`0.033` of `0.035` at `ρ = 1/20`; all of `0.006` at `ρ = 1/100`). Claims to
settle: (i) without exploration the menu of an untaken conduct is unconstrained by
non-exploitation (an instance: a market no listed trader exploits whose menu for a
conduct never taken is arbitrary), so a guard that consults it (the least-worst rule of
this round included) guarantees nothing about what he could have done; (ii) with
exploration into each conduct at rate at least `ρ` on a selected share of occasions (the
merged `MixedExplorer` is the template), the leakage is at most that on the exploration
occasions plus the guarded term, a bound of the form `ρ·(worst leakage of a conduct) +
tolerance terms`; (iii) hence **the theorem is best stated on the recorded leakage**, a
statistic of the record and his quoted menu, with the guard and exploration as what keep
it small.

**2.5 Her act** (the consultation's correction of the session). Two regrets of the act `c`
she takes: by his book `R_X(c) = max_b X(b) − X(c)`, by her own `R_J(c) = max_b J(b) −
J(c)`; `R_X(c) ≤ R_J(c) + osc(X − J)`. The informational coordinate is his value of the
act she takes less the act she would have taken on her earlier prices (this round's
switch spread); the internal coordinate is `R_J` after less before, which is regret in
execution, is a sure gain for a counterparty only where her quotes are executable, is not
delivered by any quality of his forecasts, and is stated as its own clause (this round's
Proposition P). Her prices of "this is the act I should take" are probabilities of those
sentences, not expected utilities, unless what settles them is said.

**2.6 The shape asked for.** *Definition:* no protected decision of hers made worse, by
his book or by hers. *Theorem:* (1) the leakage is the harm, both directions, relative to
K; (2) a condition on conduct is necessary: no objective stated on her record alone keeps
the leakage at zero (merged; cite it); (3) the constraint and usefulness: what complies,
the exploration trade-off; (4) her act against her own prices, separately. *Reading:*
(1) is the distinction of §5.6 between acting manipulatively, judged by his view, and her
being manipulated, judged objectively: for a market adviser the two coincide relative to
his class, and harm only a larger class could detect is harm he does not know he does.

## 3. Deliverables

Commit and push after each lettered deliverable; each commit message in a new uniquely
named file, read back before committing. Marks as in this round. A statement not proved
is not in a theorem.

**A. `LEAKAGE.md`**: 2.2 to 2.5 in order, each with its verdict in the first line, then
the proof or the instance. For 2.3 give the exact admissibility conditions under which
each direction is proved, and say which of the consultation's requirements each
condition answers; if a direction fails, the instance and the strongest true statement.
Include **item 230** as far as it goes: his market on a record that her prices and his own
conduct feed, through `exists_coupled_run`; what closes and what does not.

**B. `run.py`**: every instance and exact number in `fractions.Fraction`; the static
characterisation and the algebra of 2.3 on random exact inputs. A simulation, if you keep
one, goes in a separate file marked as exploration; no statement depends on it.

**C. Lean**, by priority; ship what closes and say what did not: (1) the static
characterisation for one claim; (2) the sequence-level soundness bound for weighted
stakes from the merged weighted called-off lemma, and (3) the completeness bound for the
attaining bettor; (4) the exploration bound of 2.4 (ii) at sequence level; (5) item 230's
instantiation; a non-vacuity witness for each headline. Sorry-free, `#print axioms`, the
three allowed axioms. File attention items within this round's scope and register each
headline as `lean-proved`. Never call `lake`: `~/.claude/scripts/safe-lake.sh build
<target>` after `~/.claude/scripts/resource-guard.sh wait 1800`.

**D. `STATEMENT.md` rewritten** (at most 220 lines; the first half page in plain words),
in the shape of 2.6 as far as A to C support it: the setting; the definition; the theorem,
first as sentences about manipulation and then exactly; one table of hypotheses (what each
says, who supplies it, the argument that it is met or *underived*, what fails without
it); what is not claimed, including: long-run average harm only, finite and sublinear
harms remain; "across his conduct" is not "caused by him" (the silence question stays the
maintainer's and is not decided); the pairing with the mistake account is a reading;
what is open. One closing paragraph on what was cut from the previous version of this
statement and why. Where a part of 2.6 does not hold, say so and state what does.

**E. `ONE-PAGE.md` rewritten** from D (at most 60 lines, at most three defined quantities
before the theorem is stated in words).

**F. `RELATED.md`** (short, new in this round): elementary scores and threshold bets
(Ehm, Gneiting, Jordan, Krüger, arXiv 1503.08195), market scoring rules, comparison of
experiments, defensive forecasting, as they bear on 2.2 and 2.3. Open a source before
citing it (web access is for this only); otherwise state the content and mark the label
as not opened. Claim no priority.

**G. The record, gates, report.** As `PROMPT.md` §3 F: `README.md`, `CURRENT.md`,
`PROVENANCE.md`; `DECISIONS.md` (§1's entry; your choices, agent-decided and reversible,
each with the rejected alternative); `state/rounds.json`; attention items brought into
line (230, 231, 233, 234), closed only where a Lean declaration or checker invocation
stands for them; an attention item for each blocker you leave; `REPORT.md` with a
follow-up section: deviations, what was not shown, every place §2 was wrong, new names
(provisional), outstanding maintainer actions, attribution; state views regenerated after
the report. Gates as there, long ones in the background with long timeouts and waited for
(stage the report first). Update the pull request's description in plain language;
auto-merge off; the merge reserved to the maintainer. Wait for every CI check and report
each one's final state from a fresh query.

## 4. Constraints

As `PROMPT.md` §4. In addition: do not call the strict condition "more exploitable" or
call her act against her own prices "exploitable" or "arbitrage" without a statement that
backs the word; "exploration", never "trial" or "audit"; do not contact any outside
model; send no text of this repository to any service.

## 5. On return

Write the same text to `/tmp/r166-fu-FINAL.md` as your last message: the commits; the
verdict on each of 2.2 to 2.5 and on item 230 in a line, then the statement or instance
behind it; the definition and the theorem as `STATEMENT.md` now words them; the table of
hypotheses; the admissibility conditions of each direction; what was cut; which Lean
parts closed and what is registered; every place §2 was wrong; every choice you made;
what is open; each gate and CI check's final state; anything in this prompt that did not
check out; anything you could not do.
