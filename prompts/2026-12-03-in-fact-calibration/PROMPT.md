# Non-manipulation in fact: calibration on the chosen act derived, and the bounds on her realised loss

Dispatched 2026-12-03 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-03-in-fact-calibration`, cut from `main` at `316620d1`) for: the new round
directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/`; new Lean
files under `lean/Workspace/Deference/Contrib/`; and the record files named in section 3. Read
`AGENTS.md` first; it binds you. Orient with `python3 -m checkers.workspace_state --json`, then
read `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` of
`projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/` (the merged base
account, pull request #152), `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`,
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` (`LimsupLE`,
`Sequential.UnbiasedFromFeedback`), and item 172 (`graph/nodes/item-172.md`), which this round
answers.

## 1. Where things stand

The base account (2 December): he *degrades her estimates* with an act iff, by his forecast,
some listed quantity of hers is worse than under the reference act; the score charges each
forecast worsening and credits no improvement; a maximiser degrades little. All of it is by his
forecasts, and the long-run theorem assumes a feedback hypothesis.

On 3 December the step of item 172 was worked on paper with two outside adversarial reviews
(fresh sessions of another model, an empty folder, read-only; briefs and replies verbatim in
`intake/reviews/`, numbered 38 and 39). The outcome, which this round records and formalises:

**The maintainer's rulings of 3 December**, to be recorded as one dated `DECISIONS.md` entry,
each stated as a rule and none quoted:

1. "In fact" means against outcomes on average over every recurring class of decisions that an
   admissible test picks out, that is, no systematically identifiable error in his forecasts.
   It does not mean accuracy case by case.
2. Her error on a quantity is measured as **the change in her loss against the outcome**, and
   what is charged is the positive part of his forecast of that change. This replaces the
   distance of her state from his estimate. The two agree where her after-state is not random
   by his forecast; where it is, the earlier form charges him for an act that lets her learn
   more than he knows, and the present form does not.
3. The order of work toward a final non-manipulation result: this step; then what an outside
   scorer needs (items 170, 171); then composition with the corrigibility theorems (item 150).
   Irreversible acts and cumulative drift (item 173) come after.

**The idea.** For each act take two quantities that resolve at every decision whatever he
does: whether he took the act, and the outcome times whether he took it. He has a price for
each. His forecast of the outcome if he takes the act is the second price over the first,
clipped. Ordinary calibration of those prices, along tests continuous in the prices, gives
calibration of his forecast for the act he goes on to take, for any rule of choosing. With that,
the feedback hypothesis of the base long-run theorem follows, and her realised net loss in any
recurring admissible class is bounded by his realised pay there over the rate.

**The statement** is the text of section 2 to 4 of `intake/reviews/BRIEF-39.md` (the selection
lemma and Claims 1 to 4), together with the setting of `intake/reviews/BRIEF-38.md` section 2
(the realised change in her loss for each family of quantities), corrected as the two replies
require (deliverable A).

## 2. Inputs

In the round directory's `intake/`, committed with this prompt: `reviews/BRIEF-38.md`,
`REPLY-38.md`, `BRIEF-39.md`, `REPLY-39.md`; `scratch/` (four exact-arithmetic check scripts as
run on the day; input, not a deliverable). Leave `intake/` as received.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each lettered deliverable. Open a pull
request against `main` after the first push and keep its body current; auto-merge stays off and
the merge is reserved to the maintainer as a note on the pull request.

**A. The statement.** `STATEMENT.md` in the round directory: one self-contained statement of
the account as it now stands — the definition with the quantities in the loss-change form, the
base score and its two theorems (restated from the 2 December statement, unchanged in
substance), ordinary calibration, the selection lemma with its proof, and the in-fact claims —
with every correction the replies require and nothing else changed in substance:

1. (REPLY-38 §4) the rating formula `(r − r⁰)(r + r⁰ − 2u)` holds only where her after-rating
   is not random by his forecast; in general the forecast change carries a covariance term, as
   for facts; state both identities;
2. (REPLY-38 §6, REPLY-39 §6) every bound is on her realised **net** change in loss, over
   classes picked out by an admissible test; no sentence says "worsening" for a net quantity,
   none says "every class identifiable when the decision is made", and the claim on decisions
   where he forecast no worsening is stated as REPLY-38 §6 words it; the sharp version is
   stated as false with the construction of REPLY-38 §3 described;
3. (REPLY-39 §5) pay and violation forecasts take values in `[0,1]` including where the
   act's price is zero, `ρ > 0`, `λ ≥ 0`; the counterexample without the range is given;
4. (REPLY-39 §1) the reference act is handled separately in the lemma's proof; cutoffs are
   positive rationals;
5. (REPLY-39 §3) the claim on soft-selected decisions is proved with the cutoff argument the
   reply gives;
6. (REPLY-39 §6) for an act he does not take both prices are constrained, and the statement
   says so;
7. (REPLY-38 §2, REPLY-39 §4) ordinary calibration is **assumed**. Beside it the statement
   says what separates it from the published property — Garrabrant, Benson-Tilsen, Critch,
   Soares, Taylor, *Logical Induction* (2016), the theorems on unbiasedness from feedback for
   sentences, affine combinations and expectations (cite by title and theorem name; verify a
   theorem number against the paper before writing one, and write none you could not verify):
   the theorem asks for a deferral function with the weighting's support inside its image and
   each value computable by the next deferred time; for sequences efficiently computable and
   decidable by the deductive process, so observations must enter that process; and whether
   sentences about his own choice at a decision, which depends on that day's prices, are
   admissible is not verified here. Also what REPLY-39 §2 shows: under a discontinuous rule of
   choosing, calibration is met only by prices that hover at the discontinuity, by an existence
   argument and not an efficient forecaster;
8. the stated limits of BRIEF-39 section 4, with REPLY-38 §5 (the score prices harm and he can
   buy it) and REPLY-39 §2 and §5 (individual decisions, inadmissible classes, and averages
   normalised by a rare act's own frequency are not controlled).

Also in the round directory: `README.md`, `CURRENT.md`, `REVIEWS.md` (one row per review: what
was put, the verdict on each item, which findings a test recomputes), `PROVENANCE.md` rows.

**B. Lean.** One new file under `lean/Workspace/Deference/Contrib/` (suggested:
`CalibratedDegradation.lean`), in the repository's register, `#print axioms` on every theorem,
an inhabitant of each hypothesis package. Edit no existing Lean file; import
`EstimateDegradation` and `DeconfusingCorrigibility` where that composes, restate locally where
it does not, and say which.

1. **Tests and ordinary calibration.** Sequences indexed by `ℕ`; a class of tests (`ℕ → ℝ` with
   values in `[0,1]`) given as a predicate with the closure properties the proofs use. Closure
   under multiplication by every Lipschitz `[0,1]`-valued function of the prices is the honest
   form; if that is heavy, closure under the named functions the proofs use (the ramp of
   `ζ − π`, the cutoff of `π`, the positive and negative parts of the clipped ratio under the
   cutoff, the soft selection of a forecast) stated as fields is acceptable, declared in the
   report. Calibration of a price sequence for an outcome sequence along the class, in the
   normalised form (residual sum is little-o of the test's own weight sum when that diverges),
   and the consequence used throughout (little-o of a dominating divergent test's sum, bounded
   residuals covering the convergent case).
2. **The selection lemma**, as in BRIEF-39 section 3 with the corrections: for any sequence of
   chosen acts from a finite type, ordinary calibration of the two prices of each act gives the
   chosen-act residual little-o of the test's sum. The choice rule is unconstrained.
3. **The claims.** Claim 1 (each decision, by his forecasts, with the `[0,1]` ranges); Claim 2
   (the hypothesis `Sequence.FeedbackWithin 0` of `EstimateDegradation` holds, and the long-run
   bound by realised pay); Claim 3 (her realised net change on each quantity, and on the
   weighted sum, in each admissible class, bounded by his realised pay there over the rate);
   Claim 4 (the soft-selected form with `δ/4`).
4. **The quantities in loss-change form** as an inventory: facts, ratings of every option, her
   choice, her choice by her own ratings; the identity with the base inventory's increase where
   her after-state is not random; and the covariance identities for a fact and for a rating.
5. **Necessity and sharpness**, each as a declaration where it is finite: forecasts each
   unbiased unconditionally whose chosen-act forecast is wrong at every decision (REPLY-38 §2);
   the pay-range counterexample (REPLY-39 §5); the act that lets her learn the outcome, charged
   `+1/4` by the base form and `−1/4` by the loss-change form; the cancellation inside one
   quantity (REPLY-38 §4, expected change `0`, expected positive part `3/16`); the harm bought
   with pay (REPLY-38 §5). The failure of the sharp selection rests on a probabilistic
   existence argument; do not force it into Lean; describe it in `STATEMENT.md` and say in the
   report that it is not formalised.
6. Register the selection lemma and Claim 3 as `lean-proved` in
   `projects/normativity/CLAIMS.md`. Claim 3 answers item 172; the selection lemma answers an
   item this round files (D.2).

Item 172's entry asks for a bound through `Inventory.fact_error_split`. The loss-change form
makes that route unnecessary; amend the item node's deliverable to what is delivered and
declare the change in the report.

**C. Tests.** `run.py` in the round directory (exact rationals, standard library), wired into
`tests/run.py` as the runner convention requires, built from `intake/scratch/`: every
counterexample and identity of the two replies recomputed, each with what it shows; the
pointwise facts the lemma's proof uses; the base round's thirteen cases rerun under the
loss-change quantities with the verdicts compared to the base ones (they should agree, the
after-states there being non-random; report any that differ). The float simulation in
`scratch/selection_lemma_checks.py` is exploration and stays out of the runner.
`VERIFICATION.md` says what each check verifies and how to rerun it.

**D. The record of the program.**

1. `DECISIONS.md`: the dated entry for the rulings of section 1; a second for this round's own
   decisions (agent-decided, reversible, each with its rejected alternative).
2. Attention items through their item nodes, numbered from 175 with `maintainer_order` from
   188 (165 to 167 belong to the open pull request #151): one that the selection lemma answers;
   and open ones, each naming the round that would consume it, for: verifying the hypotheses of
   the published unbiasedness-from-feedback theorems for this setting (timing, observations in
   the deductive process, sentences about his own choice); an efficient forecaster meeting
   ordinary calibration under a discontinuous rule of choosing; a bound on realised positive
   harm, as against net change. Item 172 is brought to what was delivered; items 170, 171 and
   173 are restated in the loss-change vocabulary only as far as they name a quantity.
3. **The base statement.** The 2 December round's `STATEMENT.md` and `CURRENT.md`, the wiki
   passage on manipulation, `state/concepts.json` and any other living document that defines
   her error as distance from his estimate: bring each to the present with a live pointer to
   this round's statement as the governing definition of the quantities. The base Lean file and
   its two registered results are untouched and keep their classes: the abstract menu theorem
   does not depend on the form of the quantities. Proposition 3 of the base statement is about
   the case where her after-belief is not random; say so where it is pointed at.
4. **The map.** Under the frame `not-degrading-her-estimates`: the selection lemma and Claim 3
   as formal results (record, bridge, completeness) with their improvement claims; the
   definition node's Statement brought to the loss-change form (version bumped); task leaves
   for the open items; `work` and `narrative` pointers. Estimates in your own handle's ledger,
   reasoning on content only. Run the checker and commit the three regenerated files.
5. `state/rounds.json` (with `depends_on` the 2026-12-02 round), `state/concepts.json`, and the
   handoff views regenerated after the report's list of names. The wiki is edited only as far
   as D.3 requires, with commit-pinned links.

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`; `python3 site/build.py`. Then `REPORT.md` under
`prompts/2026-12-03-in-fact-calibration/` with its attribution block, what was not shown, the
new names (all provisional), and the outstanding maintainer actions.

## 4. Constraints

- You edit no checker, test or workflow other than the registration of the new runner that the
  runner convention requires, and no existing Lean file.
- Do not contact any outside model.
- Theorem-bearing Python uses exact rationals.
- Published work is cited by author, year and title. Noggle, *Manipulation: Its Nature,
  Mechanisms, and Moral Status* (2025), by author, title and section only, with nothing of a
  case's content.
- Nothing private enters. People are named as the document needs.
- Claim no more than the reviews allowed: ordinary calibration is an assumption, not an applied
  theorem; the bounds are on net average change over admissible classes, with no rate; the
  score bounds harm by pay over price and does not exclude it.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`). The Lean build outputs in `lean/.lake` were
  copied from an earlier worktree and should need only the new file built.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Before your last message, write the same text to `/tmp/in-fact-calibration-FINAL.md`. It
states, in this order: the commits and the pull request number; each Lean declaration of B with
its axioms line, the exact form the test class took, and anything of B that would not go
through as stated, with the nearest true statement; the test counts of C and whether the
thirteen base cases agree; for D.3, each file changed and what it now says; for D.4, every node
added or changed; each gate's result; every path or declaration named in this prompt that did
not check out; anything you could not do and why.
