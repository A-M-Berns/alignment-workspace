# Non-manipulation as a decomposition theorem: third follow-up, the rewrite on expected-value securities

Dispatched 2026-12-30 by the maintainer through a Claude Fable 5.2 session, which wrote this prompt. You
are the executor, on the branch `round/2026-12-25-nonmanipulation-statement` (pull request
#161), head `51f98cc9` before this dispatch. A **rewrite on paper** of the page's
setting and of the statements in that setting; no Lean. Read `AGENTS.md` first; it binds you.
Write scope as in `PROMPT-followup.md`: the round directory, this directory under `prompts/`,
the record files a round touches; nothing else.

Read: `PROMPT-followup.md`, `PROMPT-followup-2.md`; the round's `STATEMENT.md`, `PROOFS.md`,
`RELATED.md`, `COMPANION.md`, `run.py`. Then, for the decision theory this pass builds on, the
merged material in that style, and say in the report what you found in each:
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` and the declarations of the
corrigibility line it rests on (the agent that maximises an expected value over a menu with
exploration into a reference action); `DesignExploration.lean`, `CalledOffBet.lean`,
`CalledOffLearner.lean`, `InductorUseful.lean`, `WeightedBet.lean`; the two-inductor notes
under `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`
(`RESULT.md`, `REPRESENTATION.md`, and whatever they cite on trust between two inductors and
on "predictable exactly when uninfluenced"); the composition round's `COMPOSITION.md` §§1, 3,
8 and `CHAIN.md` §2 for plans that carry an act and for the opportunity allowance; and the
pinned library's definition of the expected value of a logically uncertain variable.

## 1. Why, and the rulings

Walking through the page with the maintainer showed that its setting carries apparatus that a
more natural base would make native: her report on a grid with a rounding rule, her "declared
selector", an adviser who only speaks. The maintainer asked for the formalism to be
**harmonised with an underlying world of logical inductors trading on expected-value
securities**, and for a rewrite pass, after which the conditions and conclusions are walked
through again.

**The maintainer's rulings for this pass** (one dated `DECISIONS.md` entry, as rules):

1. **The base setting.** Both parties are logical inductors that trade on **expected-value
   securities**: logically uncertain variables estimating a reward conditional on taking each
   possible action from a finite menu, at each choice. A **decision theory in the background**:
   each takes the action whose expected-value security is highest, with exploration at a
   vanishing rate on top.
2. **An adviser who acts** is preferred to one who only speaks; "only speaking" is to bear
   weight only if it must.
3. **Richer questions** than one yes-or-no question, where possible.
4. The amendment rule with finitely many configurations is enough for now.
5. **Any principal first, then the two-inductor case**, and in the two-inductor case say as
   much as possible about the **comparative strengths** of the two.
6. **Conditions are stated formally**, each also in plain words.
7. The rulings of the two earlier follow-ups stand (the decomposition aim; parametric in a
   reference, a family and an amendment rule; forecast and no purpose, everything from an
   inductor's expected values; the guard applied when he acts; existing results used and
   cited; the no-catastrophe companion separate), with the standing rulings.

**Adopted for this pass, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **His exploration is into the reference action**; hers is uniform over her acts. The
   coin-assigned stretches of the page are kept as the form of his exploration that makes the
   two samples comparable.
b. **Two families of constraint on his choice, one per channel**: her *regret* in each
   protected decision (what he does to her judgment and choice: this page's subject), and her
   *opportunity*, the best payoff the decision offers (what he does to the world she chooses
   in). The second is stated here as the interface to the statement about her options; this
   page proves only what it proves about it.
c. **Her belief and her action values are both prices of hers**: her price of the answer, and
   her expected-value securities for her acts. The threshold-bet losses are kept as *belief
   coordinates* on her price of the answer, for decisions that may later be taken from it;
   decisions she actually faces are protected through her regret in them.
d. The page is ordered: the world; the conditions; the theorem for any principal; what is
   added when she is an inductor; comparative strengths; trickery and pressure; richer
   questions; what is not claimed.

## 2. The world to write down (a draft to check, repair and make precise)

- Episodes `k`; a record; outside randomness. Two markets, `P` (his) and `Q` (hers), each
  pricing logically uncertain variables with values in `[0,1]`, each unexploited by its
  declared countable list of traders.
- **Him.** A finite menu `M_k` containing the reference action `0`; an action may be a
  message, an act, or both. For a variable `X` and an action `x`, his expected-value security
  `Ê^P_k[X | a_k = x]`. He holds them for: `W_k`, his own reward, any variable; for each
  protected decision `j` of hers, her regret `Reg_{j,k}` and her opportunity `O_{j,k}`
  (`U = O − Reg`); and the belief coordinates.
- **Her.** For each decision she faces, a finite menu `B`, a reward `U_k = u(c_k, y_k)`, and
  expected-value securities `Ê^Q_k[U | c_k = b]`; and her price `p_k = Q_k(y_k = 1)` of the
  answer (or of the quantity, §4 D).
- **Decision theory.** She takes the act with the highest security, exploring uniformly at a
  vanishing rate decided by an outside draw. He takes
  `a_k ∈ argmax { Ê^P_k[W | x] : x ∈ Adm_k }`, exploring into `0`.
- **The guard.** `Adm_k` is the set of actions with, for every protected coordinate `j`,
  `Ê^P_k[Reg_j | x] − Ê^P_k[Reg_j | 0] ≤ α_k` (one inequality per coordinate, no netting),
  and, where the opportunity family is declared, `Ê^P_k[O_j | x] ≥ Ê^P_k[O_j | 0] − α_k`.
- A dictionary from the page as it stands to this world, as a table: message or plan / action;
  his forecast of a loss / his expected-value security; reference stretches / exploration
  into the reference; her report and rounding / her price of the answer; the declared
  selector / her argmax over her own securities; a covered decision / a finite decision she
  faces; the threshold bets / belief coordinates; his objective / the variable `W`;
  unexploited forecasts / securities right on average for actions actually taken; the
  lock-out / the security of an action never taken is tested by nothing.

## 3. What must be established before anything rests on it

State each as a lemma with its hypotheses, and for each say **Lean** (the declaration),
**paper** (where), **proved here**, or **target**; do not use one that is a target as if it
held.

1. *Securities are right on average for actions taken.* For an action taken infinitely often,
   the conditional expected value has vanishing signed mean error over the occasions it is
   taken, if no listed test trader exploits the market. (The page's (E2).)
2. *With exploration, no fixed action does better on a class of occasions the traders can
   pick out.* For her: on each class of occasions that a trader of her list recognises before
   she acts (for instance "his published price was `v`"), her long-run average reward is at
   least that of each fixed act on that class, less a term that vanishes with her exploration
   rate. Say exactly which traders the list must hold, what her exploration must be
   independent of, and what is known about this for the decision theory in the corrigibility
   line's formalisation.
3. *Securities for different variables hang together only in the limit.* State the coherence
   the statements need ((Coh) of the second follow-up, recast for securities) and what is and
   is not known.

## 4. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `STATEMENT.md` rewritten** (at most 540 lines; a third of a page in plain words first;
every statement marked as before, and for every statement carried over from the previous
page, whether its proof carries over unchanged, needs the change stated, or is now a target).

1. *The world* (§2), precisely, with the dictionary.
2. *The conditions*, each **formally and in plain words**, with the instance showing what
   fails without it and its four answers: the record; settlement; the outside draws; what she
   is told and when; non-exploitation of his market (in the form of §3 item 1); the guard;
   coherence where needed; the families; her declared payoffs; and, for the two-inductor
   lines, what is asked of her market. **"The answers are not his to move"** is stated
   formally (the answer at an eligible episode is measurable with respect to what precedes
   that episode's draws), with its weaker form (invariance to the coin only) and where each
   is used; and then **dropped as a standing hypothesis for an adviser who acts**: with
   `U = O − Reg`, the regret statements need no invariance, and the payoff statements carry
   the opportunity term, which is zero under invariance and is bounded by the opportunity
   family where that is declared and his securities for it are right on average. Give the
   instance in which every regret is zero and her payoff falls by `1`.
3. *The theorem for any principal*: lines I to IV in this world. (I) incentive, by his
   lights: his security for `W` against his securities for her regret, and the two incentive
   theorems with the coherence they need. (II) practice. (III) removal: the guard as a
   constrained argmax; what zero charge means for a decision she faces and for the belief
   coordinates; the largest safe menu; the form at his information where it applies. (IV) in
   outcomes: her realised regret on his sampled actions against the reference, for any rule
   of choosing among admitted actions; the selection weighting; the regret form for an acting
   adviser and the payoff form with the opportunity term.
4. *When she is an inductor*: line V, **deference costs nothing**, re-proved through §3 item
   2 if that lemma holds: on each class "his published price was `v`" she does as well as any
   fixed act, hence as well as acting on his price. Compare with the earlier route (the
   principal-side comparison accounts): which hypotheses each needs, whether the condition
   that she can pick out the reference stretches is still needed and in what form, and which
   route the page adopts. If the new route does not go through, say where it stops and keep
   the earlier proof.
5. *Comparative strengths* (ruling 5): a section stating, by how her list of traders compares
   with his and with what his action rule can be computed from: (i) what she can read of his
   actions she corrects herself (her price of the answer and her action values are right on
   average on every class her traders pick out, whatever he does); (ii) if his action rule is
   itself readable by her traders, what follows (bring in, with exact citations, what the
   two-inductor notes establish on predictability and influence); (iii) what is left for the
   guard: patterns her traders cannot read, and what she is not told; (iv) the two extreme
   cases, her list containing his and his containing hers, and what the theorem says in each.
   Each claim marked proved, cited or target.
6. *Trickery and pressure* in this world: her belief price and her action values; pressure as
   action values out of line with what her belief and her declared payoffs imply; the
   two accounts of akrasia as "he moved her belief price" and "he moved her action values";
   Proposition Inv restated; the third term as the difference between her security's
   conditional price and her unconditional price of the answer; and, for an inductor
   principal, whether an inconsistency her traders can read is arbitraged away in the long
   run (prove or mark a target).
7. *Richer questions* (ruling 3). (i) A real-valued quantity in `[0,1]` on which her decisions
   depend through its mean: the corresponding mixture representation (cite the work in
   `RELATED.md` that has it for expectiles and quantiles, verifying what it states), the
   belief coordinates it gives, and which of lines III and IV carry over; a quantile likewise
   or as a target. (ii) A question with finitely many answers: no finite family of belief
   coordinates protects every decision (give the instance: a decision on a joint state whose
   marginals are unchanged); the route is the declared family of decisions she faces and the
   proposition on narrower families. (iii) Several questions and several readings per episode.
8. *What is not claimed*, the open list, inputs with their four answers, the nine standards.

**B. `PROOFS.md`** (at most 440 lines): proofs of everything marked *proved here*; for each
statement carried over, either "unchanged" with the section of the previous version, or the
changed proof; for line V and for §3 item 2 the proof or the precise gap.

**C. `run.py`**: every exact instance of A and B; the old checks kept or corrected.

**D. `RELATED.md`** where A cites further work (the decision theory of logical inductors with
exploration, verified against a source a public reader can open; the mixture representations
for means and quantiles). `COMPANION.md` only where a sentence contradicts A.

**E. The record, gates, report**: as in `PROMPT-followup-2.md` §4 D, with a section *Third
follow-up* appended to `REPORT.md`; items for whatever A leaves as targets (numbers after the
last on `main` and on this branch); the pull request body rewritten for the round as it now
stands. Wait for every CI check and report each one's final state from a fresh query.

## 5. Constraints

As `PROMPT-followup.md` §4 and `PROMPT-followup-2.md` §5. A result of the previous page is not
dropped silently: if it does not carry over, the page says so and why. Nothing is called
shown on the strength of a target. Classical results are called classical and cited.

## 6. On return

Write the same text to `/tmp/nm-fu3-FINAL.md` as your last message: the commits; what you
found in the merged material of that style; the three lemmas of §3 with their standing; each
line of the theorem as it now reads and whether its proof carried over; line V by the new
route, or where it stopped; the comparative-strengths section in a paragraph; what richer
questions are covered; what an acting adviser changes; every choice you made; each gate and
CI check's final state; anything in this prompt that did not check out; anything you could
not do.
