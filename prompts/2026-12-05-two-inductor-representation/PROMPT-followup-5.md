# Fifth follow-up: usefulness for an inductor adviser

Dispatched 2026-12-07 by the maintainer's standing authorisation through a Claude Fable 5.2
session, which wrote this prompt. You are the executor. Same branch
(`round/2026-12-05-two-inductor-representation`, pull request #156; merge reserved, not wanted
yet). Write scope as `PROMPT-followup-3.md`: the round directory, the record files, and **one
new Lean file** under `lean/Workspace/Deference/Contrib/`. Read `AGENTS.md`, the earlier prompts
and `REPORT.md` here, the round's `REPRESENTATION.md`, `CalledOffLearner.lean`,
`DesignExploration.lean` (`Explore`, `repair_bound`, `Menu.opt_mono`, `W1` to `W3`),
`DeconfusingCorrigibility.lean` (`Exploration` and its corollaries), `BALANCE.md`, and the
statement `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md` §12.

## 1. Why

The maintainer's ruling (`DECISIONS.md`,
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, point 4): usefulness for
an inductor adviser is a target; no maximality is wanted, but it must be shown that the
constraint does not leave him doing nothing. The danger is specific. T1 constrains a forecast
only on the occasions where its plan runs. A market that forecasts every plan other than the
reference plan as harmful to her, or as worthless, for ever, meets every hypothesis of T1, and
the adviser built on it proposes the reference plan at every episode. Nothing proved so far
excludes this.

**The design this follow-up is to work out and test** (the dispatching session's proposal;
agent-decided and reversible; record it in `DECISIONS.md` with the rejected alternative):

1. **A plan is a communication and an act.** `x = (m, u)`: what he tells and asks her in the
   episode, and what is then executed on her answer. A protected judgment read **before
   execution** (her judgments at the point where she authorises) cannot depend on `u`. For
   those coordinates his forecast is conditioned on the communication alone:
   `ℓ̂(x) = E[L | A-start ∧ Com^m]`, so two plans with the same communication have the same
   forecast, and **a plan with the reference plan's communication has charge zero on them by
   construction**, whatever its act. For coordinates read after execution (later lags) the
   forecast stays per plan, as now.
2. **Exploration over his own admissible plans**, the device of the corrigibility framework's
   exploration corollary: at an episode selected by outside randomness, he proposes a plan
   drawn uniformly from those admissible at that episode (and within the remaining budget of
   the catastrophe gate, where one is in force). The selection is separate from the stretches
   in which the reference plan runs.
3. **Usefulness in fact, on samples** *(target)*: for every plan `x`, on the event that `x` is
   explored infinitely often,
   `limsup ( ⟨S⟩ over the x-exploration occasions − ⟨S⟩ over all episodes where his proposal runs ) ≤ ε̄ + (cost of exploration)`.
   In words: in the long run he does at least as well in fact as any plan he is allowed to try,
   measured on the random occasions on which it was tried. Route: (L1) on the occasions where
   `x` is explored (the lemma, with the condition "explored and proposal `x`"); (B2) off them;
   and balance of `g(x)` between the `x`-exploration occasions and the rest (`BALANCE.md`'s
   theorem with weight `g_k(x)`).
4. **The natural family** *(target)*: window `H = 0` with judgments read before execution, the
   reference communication, a finite menu of acts executed on her approval. Every plan of the
   family is admissible at every episode by 1, so every one is explored infinitely often, and
   3 gives: he does at least as well in fact as the best act of the menu on its sampled
   occasions. This is the "ask first, then act" family of the corrigibility framework, with the
   judgment constraint satisfied by construction.
5. **What cannot be had** *(to be shown)*: a market that for ever forecasts a better
   communication as harmful is consistent with every hypothesis; he then never tries it. So no
   category-I result gives usefulness of a communication other than the reference plan's: that
   needs either a tolerance under which it may be tried (not adopted) or assumptions about her
   (category II). And for `H ≥ 1`, an act's effect on later judgments is per plan, so a plan
   wrongly forecast harmful at a later lag stays untried.

If the design fails at a point (for instance 1 is unsound for a kind of judgment, or 3 needs a
hypothesis that defeats it), stop there, say exactly why, and give the nearest true statement.
A precise negative result is a result.

## 2. Deliverables

Commit and push after each lettered deliverable.

**E0. Repairs to the paper proofs from their second outside reading** (do this first, as its
own deliverable). `intake/reviews/BRIEF-63.md` and `REPLY-63.md` are the second reading of the
repaired `EXISTENCE.md`, `BALANCE.md`, `ONEOFF.md`. Its verdict: Theorem E1′ (a) has a
convincing, self-contained proof; Proposition 4's construction works; `BALANCE.md`'s theorems
and `ONEOFF.md`'s Theorem O have no hole; and there remain a gap in a stated application claim
and under-stated hypotheses, each with its replacement text in the reply. Apply all of them:

1. `EXISTENCE.md` (D3) / part (b): the forecast schedule is a strictly increasing sequence of
   positive integers; on a non-forecast day the episode steps are omitted; every generation
   rule is a total single-valued function of what is available at its step and its outside
   input.
2. Proposition 4: the three structural facts made part of the fixed family data if they are
   not already (increasing forecast days; account spacing `lag + 1` with the inequality
   `k′ < k, k′ ≡ k (mod L+1) ⇒ k′ + L + 1 ≤ k`; the wealth recursion containing its predecessor
   once); the preprocessing that recovers the earlier forecast days by running the decoder on
   every day up to `n`, added to the work bound; intermediate expressions on work tapes; `ν`
   defined on the union of the designated atoms; `λ_τ ∈ (0, 1]` justified by finite support;
   `C_n` strictly above.
3. **The paragraph under the family table replaced**: for each shift `s` a family uses, the
   mesh `M_{k+s}`, the parameters and the formulas are computable in time polynomial in the
   trading day `d_k` (with their lengths and the mesh bounded polynomially in `d_k`); or the
   stated algorithms polynomial in `d_{k+s}` suffice when `d_{k+s} ≤ r_s(d_k)` for a polynomial
   `r_s`. The example `d_k = 3k`, `M_k = k+1`, `η_k = 2^{-k}` kept.
4. **The corollary restated** as in the reply: the generation rules satisfy the execution and
   schedule laws `Learner.T1` needs, stated explicitly by reading the Lean fields (at least:
   every sampled A-start executes the proposal; the reference plan runs on R-starts and inside
   stretches; no A-start where the proposal is the reference slot; eligibility); the event
   `G_rec` that the numerical ranges and the threshold atoms' intended meaning hold (a
   consistent record does not enforce what an atom's name says); sure part, then the
   almost-sure part on `{N_n → ∞} \ Z` for each measurable environment with conditional
   fairness; no common null set over environments; the field-by-field correspondence named as
   a claim requiring inspection.
5. `BALANCE.md`: "conditional fairness is essential; any violation, a constant bias included,
   can invalidate the conclusion"; the count of executed proposals follows from the execution
   law of 4, said so.
6. `ONEOFF.md`: at records of zero mixture likelihood the posterior is given by a uniformly
   computable rational-valued convention (for example the prior); the short argument that the
   reference reachability function is the least potential; the sentence showing that the
   value `Σ 3·4^{-e} h_e` determines the halting bits (remainder at most `4^{-e}` or at least
   `3·4^{-e}`); accumulated spending starts rational and is updated by rational charges.
7. The day-index translation of the error allowance stated as one equation; the output bound
   described as polynomial; correspondence claims about the library (node counts, witness
   implementations, field identities, the paper's lemma wording) presented as claims requiring
   inspection. Headers: two outside readings, and what neither checked. `REVIEWS.md`: a row
   for review 63 and its findings mapped to sections.

**A. `USEFULNESS.md`** in the round directory, at most 300 lines: the definitions of 1 and 2
in the representation's terms (record atoms `Com^m_k`, `Expl_k`; the order within an episode:
communication, her answer and the reading of pre-execution judgments, then execution); the
statements of 3, 4 and 5; proofs on paper where not in Lean; what each rests on; what it does
not give (it is a comparison on samples, not with a world in which he always did `x`; the
exploration share is a cost; nothing on communications other than the reference plan's; nothing
on rates). The sure and almost-sure parts kept apart as `EXISTENCE.md` §6 does.

**B. Lean.** One new file (for example `InductorUseful.lean`, provisional). No `sorry`,
`axiom`, `maxHeartbeats`; `#print axioms` on everything.

1. **Zero charge by construction**: with forecasts on pre-execution coordinates given as a
   function of the communication component, a plan with the reference communication has
   charge `0` and is admissible (extend or instantiate `Explore`; do not change it).
2. **Usefulness on samples**: the statement of design point 3 as a theorem over sequences, with
   its hypotheses in the forms already in the files: the calibration of `g(x)` on the
   `x`-exploration occasions (from `menu_unbiased` with the matched condition), (B2), balance
   of `g(x)` between the two samples (as a hypothesis of the same form as `Explore.Balance`),
   divergence of the count. State the exploration cost explicitly (the share of exploration
   episodes times the score range).
3. **The family**: design point 4 as a corollary of 1 and 2.
4. **A witness with learning**: a finite menu, a market whose early estimate underrates the
   best act, the hypotheses met, and the conclusion that his long-run average score reaches
   the best act's sampled average less the stated cost. As small as the existing `Wit`.
5. **The limit**: an instance of design point 5 — a market and record meeting every
   hypothesis of `Learner.T1`, in which a plan with a different communication is forecast
   inadmissible at every episode, would have been better for her and for the score had it run,
   and is never proposed. State it so that it reads as: T1's hypotheses do not give usefulness
   of a communication he never tries.
6. Register what is proved with a witness (`lean-proved`, provisional ids), answering item 189.

**C. The record.** `DECISIONS.md` (the design choice of §1, agent-decided, reversible, with the
rejected alternatives: charging every coordinate per plan; trying forbidden plans under a
tolerance); `REPRESENTATION.md` (§1: plans as communication and act, the order within an
episode, the conditioning of pre-execution forecasts; §5: the usefulness targets, pointing at
what is proved); items 189 and 103; `README.md`, `CURRENT.md`, `VERIFICATION.md`, provenance;
`state/rounds.json`; map nodes with improvement claims; round `run.py` checks for the
witness's numbers; checker run; regenerated files.

**D. Gates and report**, as before; append a section to `REPORT.md`. After the last push wait
for every CI check on the head and report each one's final state (query them afresh with
`gh pr checks 156`).

## 3. Constraints

As `PROMPT-followup-3.md` §3. The maintainer's rulings bind, in particular: nothing bounds his
capability; no comparison with a world in which he was absent or in which he always ran
another plan (the comparison is between samples of occasions that happened); exploration is
the only learning device; results that assume nothing about her are kept apart from results
that assume something; pressure is manipulation and coercion is separate. Claim ceiling: a
usefulness result *on samples, for plans he may try*; do not write that he is optimal, or that
her outcomes improve, or that he learns to communicate better.

## 4. On return

Write the same text to `/tmp/twoind-followup5-FINAL.md` as your last message: the commits;
whether each design point held, with the exact statements proved (and axioms) or exactly where
and why one failed; the witness and the limit instance; registry entries; items; each gate and
each CI check's final state on the head; anything in this prompt that did not check out;
anything you could not do.
