# The principal's side, first follow-up: the randomised report as the main form, the corrections, and the fit with the merged result

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-principal-side` (pull request
#158; the branch now contains `main` with pull request #157 merged, so the composition round's
files are present and may be cited by path). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-principal-side/`; this directory under
`prompts/`; the record files a round touches. **No Lean file is added or changed, and no file
of another round is edited.** Read `AGENTS.md` first; it binds you. Then read this round's
`PROMPT.md`, `REPORT.md` and `REFVALUE.md` in full, and, in
`projects/normativity/legitimacy/rounds/2026-12-07-composition/`: `TRUST.md` §§2, 5,
`CHAIN.md` §§1, 2, 5, `COMPOSITION.md` §1 (the order within an episode, the outside draws, the
starts), `INPUTS.md`.

## 1. What happened, and the rulings

`REFVALUE.md` went to an outside review (review 71). Every numerical instance it gave was
encoded and reproduces. Its findings are stated in section 2 as content; file it in a new
`REVIEWS.md` in the round directory as an intake summary in your own words, with a table of
finding, status and where fixed. In one line: the binary argument stands; the open question on
the margin has a negative answer; a deterministic report on a grid is the wrong main form.

**The maintainer's rulings of 2026-12-07, second set for this round** (one dated `DECISIONS.md`
entry, as rules):

1. **The form the whole theorem is built on is the randomised report on the grid**: her price
   is rounded to one of the two adjacent grid points with probabilities proportional to its
   position between them. It keeps the grid reports the merged result is stated for and has no
   margin term.
2. **Beside it, the form for one who can use her exact price**: a continuous, slightly
   smoothed best response to her unrounded price, whose only error is the smoothing.
3. **The deterministic report is a remark**, kept for an interface that forces it, with the
   counterexample beside it.
4. **"Everything she had at the time" is narrowed to what is true**: rules computed from her
   record and earlier prices, and continuous functions of the current prices; not arbitrary
   tests of the current price.
5. **"By her own lights" stays not shown**, with the lemma it would need stated.
6. Standing rulings bind as in `PROMPT.md` §1; a hypothesis must be defensible and do work,
   and a necessity instance is welcome evidence and not a requirement.

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `REFVALUE.md` restructured**, at most 400 lines.

1. *The main theorem (randomised report).* First for the mixture's utility: under the
   non-exploitation hypothesis for the stake of the randomised report, `ε_R ≤ H/(4G)`. Then
   **the realised form, proved**: state the filtration exactly (the information before the
   report draw determines her price, the rounding probabilities, the selector and membership
   of the sample; conditional on it and on the answer, the realised report has the stated
   law); because settlement is delayed, split the episodes into the finitely many residue
   classes that separate readings by more than the lag, apply the strong law for bounded
   martingale differences along the sample within each class, normalise by the number of
   sampled occasions, and combine. Give the instance in which the condition fails (the answer
   set to the opposite of the drawn act under `u = 1[a = y]`: mixture utility `1/2`, realised
   `0`).
2. *The form for the exact price (continuous response)* *(prove)*. If `σ_k(r)` is a
   continuous mixture that is `η_k`-optimal at the price `r`, then
   `u(δ_k, y_k) − u(σ_k(r_k), y_k) ≤ η_k + h(δ_k; σ_k(r_k))(y_k − r_k)`, the stake is continuous
   with no repair, and `ε_R ≤ limsup ⟨η⟩`. An explicit `σ`: quadratic regularisation,
   `σ_θ(r) = argmax over mixtures π of Σ_a π_a v_a(r) − (θ/2) Σ_a π_a²` with
   `v_a(r) = (1 − r) u(a, 0) + r u(a, 1)`: prove it is unique, continuous, within `θ/2` of best,
   and say how it is written as a feature (piecewise affine; the projection onto the simplex by
   maxima and sums for a fixed finite set of acts). With `θ_k → 0`. What the one deferring
   needs (her price or the mixture, not a coarse report), and that a realised act drawn from
   the mixture needs item 1's condition.
3. *The deterministic report, as a remark.* Repair A with its margin term; the tapered stake's
   cost corrected to `(D_0 + D_1) φ_m` (instance: eleven acts with `u(a_j, y) = 2 x_j y − x_j²`,
   `x_j = j/10`; `δ = a_0`, price `19/20` rounded to `1`, `y = 0`: a gap of `1` against
   `1/10 + 1/5`). **The negative answer** *(prove)*: a fresh question each episode whose answer
   is entered after her price as `y_k = 1[r_k < b]`, `b = 11/20`, `G = 10`; for a market
   unexploited by the whole class the stake `b − r` gives `⟨|r − b|⟩ → 0`
   (`(b − r)(y − r) ≥ min(b, 1 − b)|r − b|`), constant stakes give `⟨y⟩ → b`, the selector bets
   exactly when `y = 0`, and passing always beats it by `b(1 − b) = 99/400` against a rounding
   term `1/20`, with `φ_m = 1` for every margin. State exactly what this settles (the margin
   term cannot be dropped, nor `φ_m` bounded, where the answer may depend on her price) and
   what it does not (questions whose answer cannot depend on her price). Check that this
   generation rule is admissible in the sense of the earlier round's coupled construction,
   and say so or say what fails.
4. *Smaller corrections.* The cases `D_0 + D_1 = 0` and `h = 0`; one sign and a sequence of
   stake fractions tending to zero suffice for the theorem, both signs for the tie
   proposition; the tie proposition's cutoff vanishes at every boundary of every relevant
   cell and the sample gate is in the stake; instance (iii) with one account and immediate
   settlement, or its accounts verified; the opening's "every statement is category II"
   replaced (the pointwise inequalities and sequence-level steps assume nothing of her).
5. *Several answers.* Project her atom prices onto the probability simplex, round the
   projection, and carry the incoherence error `D_max ⟨|Σ_y r(y) − 1|⟩`, with the traders that
   drive it to zero; the instance `r = (1, 1)`; the costs (`2^d` joint atoms for `d` questions;
   the simplex grid's size) stated; the randomised form for more than two answers if you can
   give it, otherwise marked.
6. *What is compared with what.* The comparator class restated under ruling 4, with the
   instance showing why (in item 3's world a rule reading `r_k` knows the answer). That the
   bound is for each fixed rule, not uniformly over the class.
7. *The membership target as a compiler*: a uniform construction from (decision problem,
   rule, selector, sample) to the full comparison-account trader within the clock: what it
   must produce (the question, the reading schedule and the sample gate through efficient
   interfaces; the accounts and their bookkeeping; encodings; rank and size) and which of
   these the earlier round's membership proposition already covers. A target; do not claim it.
8. *By her own lights*, as a stated target: the lemma needed (her current expectation of the
   future comparison gain is asymptotically non-positive, for the stated stakes), and the
   illustration that "no expected net update" is not enough (future price `1/4` or `3/4`, the
   answer `1` exactly when the price is `1/4`).
9. *The strongest true sentence* about her judgment under his plans, given membership and the
   merged preservation result, and what still separates it from ruling 1 of `PROMPT.md`.
10. The inputs table and the standards table revised: bounded settlement is a restriction of
    domain; the sample must be recognisable to her trader at its reading time through an
    efficient interface; the coin's independence from the answer is a condition on the
    environment; small margins are not improvable for an inductor; "defensible and not
    redundant" as the fifth standard.

**B. `FIT.md`**, at most 140 lines: whether this result joins the merged one, checked against
the merged files and changing none of them. (1) *The randomised report inside the merged
result*: go through `TRUST.md` §2 (the grid, (Gr), (Sel), Lemma T1 to Proposition T4) and
`CHAIN.md` §2 and say, statement by statement, whether it holds as written when her report is
the randomised rounding of her price, and what, if anything, relied on the rounding being
deterministic. (2) *The benchmark*: `TRUST.md`'s comparison is against a declared rule on her
record at the reference starts; this round's is against a rule on her observation at sampled
episodes under the reference plan. Are the rule classes the same; is the sample the same; and
**is membership of a reference start recognisable to her trader at its reading time** (it
depends on the outside selection and coin of `COMPOSITION.md` §1: say exactly when each is
drawn relative to her reading day, and whether the sample this round needs can be the
reference starts, or must be a different sample, and what the join then says)? (3) The
statement of the join as it would read, with every error term, or the exact obstacle. (4) The
list of sentences that would have to change in the composition round's files, as a list for a
later round; do not edit them.

**C. The record, gates, report.** `run.py` extended to recompute every exact number of A and
B; `REVIEWS.md`; `DECISIONS.md` (the rulings; your choices, agent-decided); `README.md`,
`CURRENT.md` (standing of each part), `PROVENANCE.md`; `state/rounds.json`; item 204 updated;
map pointers, regenerated files, the handoff views rerun after the report's names list. A
section *First follow-up* appended to `REPORT.md`. Another round may be running on this
machine: `~/.claude/scripts/resource-guard.sh wait 1800` before the heavy gate.
`python3 tests/run.py` in the background with a long timeout, waited for (stage the report
first); `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`. Rewrite the pull
request body to describe the round as it now stands, in plain language, keeping its Model
attribution section; wait for every CI check on the new head and report each one's final state
from a fresh query.

## 3. Constraints

As `PROMPT.md` §3. No Lean; no checker, test or workflow edited; never call `lake`; no file of
another round edited. Do not contact any outside model. Nothing private. Commits signed off,
trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push; stay on the branch; do not merge. Exact
arithmetic. Claim ceiling as before: proofs on paper at sequence level; membership and
existence are targets; nothing is "shown worth deferring to" beyond that.

## 4. On return

Write the same text to `/tmp/principal-side-fu1-FINAL.md` as your last message: the commits;
the main theorem in its two forms with what is proved of the realised one; the continuous
form and its explicit response; the negative answer and whether its world is admissible; the
verdicts of `FIT.md`, in particular whether a reference start is recognisable to her trader
and how the join reads; every choice you made; each gate and CI check's final state; anything
in this prompt that did not check out; anything you could not do.
