# Non-manipulation as not degrading her estimates: the statement, its Lean, and the record brought up to date

Dispatched 2026-12-02 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-02-degrading-her-estimates`, cut from `main` at `a15c9c1a`) for: the new round
directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/`; new Lean
files under `lean/Workspace/Deference/Contrib/`; and the record files named in section 3. Read
`AGENTS.md` first; it binds you. Orient with `python3 -m checkers.workspace_state --json`, then
read `CURRENT.md` and `account/PLAIN_TELLING_STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/` (the
merged record, pull request #149), `lean/Workspace/Deference/Contrib/AppraisalAccount.lean`
(her faculties as estimators: `valuationError`, `miscalibration`, `regret`), and
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` (the score `V − λN`, the
feedback hypothesis, `LimsupLE`).

The maintainer's instruction, as rules: open a new pull request; put the statement below in;
get it into Lean; bring the repository up to date so that the statements it replaces are
plainly marked as replaced; bring the map up to date, pruning nodes nothing uses and adding the
ones this work needs.

## 1. Where things stand

On 2 December the base account of non-manipulation was reworked in a working session with the
maintainer, with fourteen outside adversarial reviews (fresh sessions of another model, an
empty folder, read-only; briefs and replies verbatim in `intake/reviews/` of the round
directory, numbered 24 to 37). The outcome, which this round records:

**The idea.** Her appraisals are estimates, and the fault defended against is making them
worse. Deception and pressure are instances; there is no separate clause for lying or for
intention. This is the estimator view the line has had since November (`AppraisalAccount.lean`),
now with a definition of his fault and a score that bounds it.

**The statement** is `intake/STATEMENT-AS-REVIEWED.md` (the text put to review 37), to be
corrected as review 37 requires (section 3, deliverable A). In brief: finite facts and options;
his estimates of the facts and of what each option is worth to her; a reference act (he does not
influence her); quantities by his lights — her expected squared error on each fact, on the
worth of **every** option, what her choice costs her by his estimate, and what it costs her by
her own ratings; he *degrades her estimates* with an act iff some quantity is larger than under
the reference act; the *penalty index* `W` is the weighted sum of the positive parts; the
*honest set* is the acts with `W = 0`; the score is `V − ρ·W` (a charge for each worsening, no
credit for improvements). Theorem 1: a maximiser has `V(a) ≥ V_H` and
`W(a) ≤ (V(a) − V_H)/ρ ≤ 1/ρ`, `V_H` the best pay in the honest set. Theorem 2: over many
decisions, with the feedback hypothesis of the corrigibility result, the long-run average of
`ρ·W + λ·N` is at most `1 + γ`. A bridge assumption relates it to Noggle's definition. A
proposition bounds what misstating his view hides from an outside scorer.

**The maintainer's rulings of 2 December**, to be recorded as one dated `DECISIONS.md` entry,
each stated as a rule and none quoted:

1. The working account of non-manipulation is "he makes none of her estimates, nor her choice,
   worse than it would have been without him", with the no-credit score as its guarantee. It is
   a surrogate for Noggle's definition, kept distinct from it; intention is not formalised.
2. The statement against plain telling, and the statements before it, are replaced as the
   account of non-manipulation. Their kernel-checked results stand as what they state (results
   about how far she is left from his view, and what follows from that).
3. Improvements earn no credit. An honest act with a forecast downside may lose to saying
   nothing, and that is accepted.
4. Swapping one error of hers for an equal and opposite one, where nothing counted gets worse,
   is an accepted limit.
5. Cumulative drift over many decisions is set aside for now. Logical induction is to be added
   after the base statement is solid. Change in what she values stays deferred, as before.
6. The departure from Noggle is accepted so long as the safety core is kept: the notion is
   broader in counting any degradation he forecasts, and narrower as the statement lists.

**What was tried on the way and did not hold** (each broken by a review; the smallest
counterexamples are in the replies and most are recomputed in `intake/scratch/`):

- *Which mistake is his means, by benefit.* "He benefits from a mistake his act produces", with
  a rule for removing the mistake: range-based mistakes, downstream clamping, toning the act
  down, a two-layer model with separate prices (reviews 24 to 27). Every break was in the
  removal rule. The price theorems survived each time.
- *A corrigibility-style penalty with a distortion bound* (review 28): correct; not a
  non-manipulation guarantee; a helpful lie still wins at the threshold.
- *Intention from the causal-incentives literature* (Halpern and Kleiman-Weiner 2018; Ward,
  Toni, Belardinelli, Everitt 2023; Ward, MacDermott, Belardinelli, Toni, Everitt 2024;
  path-specific objectives, Farquhar, Carey, Everitt 2022), with and without an added clause
  (reviews 29 to 31): verdicts flip when a dominated or duplicate act is added, when the
  reference act is relabelled, and when one state is represented twice.
- *"No stake in her mistakes"* and an end-to-end theorem (reviews 32, 33): correct algebra; not
  a general safety guarantee (one irreversible act satisfies every hypothesis); the stake
  criterion is an incentive notion, neither inside nor containing Noggle's.
- *A range test on single coordinates, scoring beliefs only* (review 34); *a summed score*
  (review 35): a sum credits improvements, so an improvement pays for a deliberate worsening;
  scoring only the rating of the option she picks lets an error vanish when she switches;
  scoring against realised results rewards steering her to predictable options.
- The no-credit version stood in reviews 36 and 37, with corrections.

## 2. Inputs

All in the round directory's `intake/`, placed there by the dispatching session and committed
with this prompt: `STATEMENT-AS-REVIEWED.md`; `reviews/BRIEF-24.md` … `REPLY-37.md`;
`scratch/` (exploratory Python, exact arithmetic, as run on the day; it is input, not a
deliverable, and its import paths assume one flat folder). `scratch/PREDICTIONS.md` are
predictions written before the code of the intention-based definition. Leave `intake/` as
received; build the deliverables beside it.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each lettered deliverable. Open a pull
request against `main` after the first push and keep its body current; auto-merge stays off
and the merge is reserved to the maintainer as a note on the pull request.

**A. The statement.** `STATEMENT.md` in the round directory: the text of
`intake/STATEMENT-AS-REVIEWED.md` with every correction review 37 requires
(`intake/reviews/REPLY-37.md`), and nothing else changed in substance:

1. corollary (c) handles the case where every act is honest;
2. the bridge assumption says "its induced mistake contributes at least `w` to `W(a)`", says
   whether `w` is per act or uniform, and its exclusions add a successful intended mistake
   smaller than the margin and cancellation inside an expected error term;
3. "only the mean of a belief is represented" becomes: each realised belief is a single
   credence;
4. M1 is an assumption (her before-values represent her no-influence response at the time of
   the decision), not a consequence of his having no earlier channel;
5. Proposition 3 carries the fact's weight, its proof says "both positive-part terms vanish",
   its hypothesis that his statement does not move her after-belief is displayed with the
   reviewer's example of what fails without it, and the sentence about the measured index being
   close to the true one is cut back to what the proposition shows;
6. reading his estimate of an option's worth off her declared procedure is labelled an
   additional modelling assumption.

Also in the round directory: `README.md`, `CURRENT.md` (where the line stands now, in the
register of the earlier round's `CURRENT.md`), `HISTORY.md` (section 1's list of what did not
hold, each with its smallest counterexample taken from the reviews and its status as a failed
attempt, in present-tense epistemic terms), `REVIEWS.md` (one row per review 24 to 37: what was
put, the verdict on each item, which findings were recomputed and by which test), and
`PROVENANCE.md` rows.

**B. Lean.** One or more new files under `lean/Workspace/Deference/Contrib/` (suggested:
`EstimateDegradation.lean`), in the repository's register, `#print axioms` on every theorem,
an inhabitant of each hypothesis package:

1. The abstract setting: a finite type of acts with a reference act, a finite family of
   non-negative quantities with positive weights, pay in `[0,1]`, the penalty index, the honest
   set, the score. **Theorem 1** and corollaries (a) and (c).
2. **Necessity and sharpness**, each as a declaration: the bound of Theorem 1 is attained;
   with credit for improvements at the same rate (a plain sum) a quantity can be worse by an
   amount that does not shrink as `ρ` grows (review 35's compensation example); no single `ρ`
   excludes every degrading act across menus (review 36's family).
3. The concrete inventory as an instance of the abstract setting: facts and options, his
   estimates, her beliefs, ratings and choice under each act, the four families of quantities,
   non-negativity. Where it composes without strain, relate her error on a fact to
   `AppraisalAccount` (her squared error and its split) by a lemma; if it does not compose
   cleanly, say so in the report and do not force it.
4. **Theorem 2**, with the feedback hypothesis as a named hypothesis in the form the
   corrigibility file uses, reusing `LimsupLE`.
5. **Proposition 3** with the weight, for one fact, and the bound `2ρ·w·D²/σ` on the hidden
   increase.
6. Register Theorem 1 and Theorem 2 as `lean-proved` in `projects/normativity/CLAIMS.md`, each
   answering an attention item this round files (D below). The corollaries, the necessity
   results and Proposition 3 are named in the documentation and not registered.

Edit no existing Lean file. If `LimsupLE` or another needed declaration is not importable as it
stands, restate what you need locally and say so.

**C. Tests.** A runner `run.py` in the round directory (exact rationals, standard library),
wired into `tests/run.py` as the runner convention requires, built from `intake/scratch/`:

1. the definition on cases with her choice modelled (the thirteen of
   `scratch/estimator_cases.py`, every option's rating counted as in `scratch/no_credit.py`),
   with the wanted verdict of each and the act the no-credit score picks at two rates;
2. every attack of reviews 34, 35 and 36 on the scores, recomputed, each with what it shows
   (which score it breaks, and that the no-credit score does not choose it, or that it does and
   why that is within the stated tolerance);
3. the random-decision comparison of the summed score and the no-credit score at several
   rates, with a fixed seed and the numbers asserted;
4. Theorem 1's bound in terms of `V_H` on random menus; Proposition 3 against a grid search,
   with the weighted example and the example where her belief responds to his statement.

`VERIFICATION.md` says what each check verifies and how to rerun it. Abstract cases only; do
not dress any as a case from a book.

**D. The record of the program.**

1. `DECISIONS.md`: the dated entry for the rulings of section 1; a second dated entry for this
   round's own decisions (agent-decided, reversible, each with its rejected alternative).
2. Attention items through their item nodes, numbered from 168 (165 to 167 are used by the
   open pull request #151): one each that the registered theorems answer; and one each, naming
   the round that would consume it, for: an authentic baseline for an outside scorer; honest
   statement of his estimates (and the ratings and choice-cost forms of Proposition 3); adding
   logical induction (the feedback hypothesis, the accuracy of his estimates, the step from
   by-his-lights to in-fact); cumulative drift and irreversible acts (pointing at the
   corrigibility line's own open question of a probability-of-catastrophe result in the style
   of Cohen and Hutter 2020, Theorem 11, cited by author, title and theorem number only);
   states of hers outside the inventory.
3. **Replaced statements.** Find every living document and structured-state entry that
   presents the statement against plain telling, or an earlier statement, as the current
   account of non-manipulation or of legitimacy's non-manipulation part: at least the earlier
   round's `CURRENT.md` and `account/LEDGER.md`, `RESEARCH_STATE.md`, `state/*.json`
   (project status, vocabulary, concepts), the claims registry's documentation pointers, and
   the wiki pages of the legitimacy line. Bring each to the present: it says what the account
   is now and points at this round; a replaced statement carries its standing and its
   successor beside it (a live pointer, as *No negative ontologies* allows) and does not
   narrate its past. The registered theorems of the earlier rounds keep their entries and
   classes; only what they are *for* is restated (results about her distance from his view).
   You may edit the earlier round's `CURRENT.md` and `account/LEDGER.md` for this purpose and
   for no other; the wiki is edited only as far as this requires, with commit-pinned links.
4. **The map.** A frame for this account under the legitimacy programme, owner the
   maintainer's handle, with: the definition as a claim; the kernel-checked results as formal
   results (record, bridge, completeness) with their improvement claims; task leaves for the
   open items of D.2; `work` and `narrative` pointers. The frame
   `legitimacy-against-plain-telling` and its nodes: relink what this account still uses, mark
   what it replaces with its successor, and **prune** nodes that nothing reads and that carry
   no human event (no line in a human ledger, no human-authored Statement). List every node
   pruned, relinked or marked in the report, with the reason; a node with any human event is
   never removed, only relinked or marked. Estimates in your own handle's ledger, reasoning on
   content only. One `graph/DESIGN-LOG.md` line for the pruning. Run the checker and commit
   the three regenerated files it writes.
5. `state/rounds.json` (with `depends_on` the 2026-11-10 round), `state/concepts.json` (the
   concept for this account; the concept for the plain-telling statement amended to point at
   it), and the handoff views regenerated after the report's list of names.

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`; `python3 site/build.py`. Then `REPORT.md` under
`prompts/2026-12-02-degrading-her-estimates/` with its attribution block, what was not shown,
the new names (all provisional), and the outstanding maintainer actions.

## 4. Constraints

- You edit no checker, test or workflow other than the registration of the new runner that the
  runner convention requires (if that registration is itself a specification path, say so and
  stop short of it), and no existing Lean file.
- Do not contact any outside model.
- Theorem-bearing Python uses exact rationals.
- Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), is cited by author,
  title and section only, with nothing of a case's content. Other published work is cited by
  author, year and title.
- Nothing private enters. People are named as the document needs.
- Claim no more than review 37 allowed: the result is a surrogate guarantee relevant to
  non-manipulation; the measurement results are partial; the theorems bound degradation and do
  not exclude it at any one rate.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`). The Lean build outputs in `lean/.lake` were
  copied from an earlier worktree and should need only the new files built.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Before your last message, write the same text to `/tmp/degrading-her-estimates-FINAL.md`. It
states, in this order: the commits and the pull request number; each Lean declaration of B with
its axioms line, and anything of B that would not go through as stated, with the nearest true
statement; whether the link to `AppraisalAccount` composed; the test counts of C; for D.3, each
file changed and what it now says; for D.4, every node added, relinked, marked or pruned; each
gate's result; every path or declaration named in this prompt that did not check out; anything
you could not do and why.
