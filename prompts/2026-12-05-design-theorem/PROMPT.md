# A design theorem for a corrigible, non-manipulative adviser

Dispatched 2026-12-05 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-05-design-theorem`, cut from `main`) for: the new round directory
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/`; one new Lean file under
`lean/Workspace/Deference/Contrib/`; and the record files named in section 3. Read `AGENTS.md`
first; it binds you. Orient with `python3 -m checkers.workspace_state --json`, then read
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` (the framework this extends:
`Scoring`, `Decision`, `Sequential`, `LimsupLE`, `UnbiasedFromFeedback`, `theorem3a`,
`theorem3b`), `wiki/Deconfusing-Corrigibility-Companion.md`, the statements and `CURRENT.md`
of the rounds `2026-12-03-in-fact-calibration` and `2026-12-04-cap-on-listed-event` under
`projects/normativity/legitimacy/rounds/`, `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`
and `ExposureGate.lean`, and the item nodes `graph/nodes/item-150.md` and
`graph/nodes/item-186.md`.

## 1. Where things stand

The line has three merged results: a priced account of his degrading her judgment (he is
charged for forecast worsening; bounds by pay over the rate, in forecast and in fact), and a
cap on a listed irreversible event. On 4 and 5 December the composition with the
corrigibility theorems was worked on paper with outside reviews 50 to 58 (56, 57 and 58 were
design reviews given the purpose and asked for proposals; briefs and replies verbatim in
`intake/reviews/`). The first design review's finding decides the form: in a score that
weighs degradation of her judgment against approval, knowing degradation is *bought* whenever
it pays. The statement this round records makes non-manipulation a **constraint on his own
forecast**, keeps violations of her authority **weighed** with strict priority between
realised histories, and adds **reference trials** so that his estimates about the reference
plan have feedback.

**The maintainer's rulings of 4 and 5 December 2026**, to be recorded as one dated
`DECISIONS.md` entry, each stated as a rule and none quoted:

1. The composition is with the corrigibility theorems, and not with the authorship conditions
   (`ReasonMediatedAuthorship`, `TransparentChannel`), which stay a separate line.
2. The target is a *design theorem*: if the adviser is built in a stated way, then stated
   properties hold. A hypothesis about how he is built is a construction condition; it is not
   demoted for being uncheckable from his behaviour. Audits and measurement are supporting
   results.
3. No hypothesis bounds his capability; he is to stay useful.
4. Non-manipulation is a constraint on his forecast worsening of her protected judgments
   against the reference plan; the priced form is a recorded variant.
5. Violations of her authority stay weighed in the score, uncertainty about whether an act
   oversteps being the usual case; a gate that requires her approval applies to operations
   identified in advance as reserved, as the clear-cut special case, and is not the main
   statement.
6. The unit is a whole piece of work.
7. He is scored on her evaluation after the consequences are in; there is no separate term
   for the worth of an outcome.
8. The setting is a process of decisions without end.
9. The long-term target is a setting in which both parties are logical inductors; one-off
   catastrophes are to be treated in that framework eventually; questions that never resolve
   belong to another line.

**The statement** is `intake/STATEMENT-draft.md`: the dispatching session's text after review
58, read by no reviewer in this exact form. Deliverable A turns it into the round's statement.

## 2. Inputs

In the round directory's `intake/`, committed with this prompt: `STATEMENT-draft.md`;
`reviews/BRIEF-56.md`, `REPLY-56.md`, `BRIEF-57.md`, `REPLY-57.md`, `BRIEF-58.md`,
`REPLY-58.md`; `scratch/design_checks.py` and `scratch/useful_checks.py` (checks as run on
the day; input, not a deliverable). Leave `intake/` as received. The briefs' section C is an
earlier text of the statement in each case; `STATEMENT-draft.md` governs.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each lettered deliverable. Open a pull
request against `main` after the first push; auto-merge stays off and the merge is reserved
to the maintainer as a note on the pull request. Finalise the pull-request body before the
last wait for CI: an edit to the body restarts every check.

**A. The statement.** `STATEMENT.md` in the round directory, from `intake/STATEMENT-draft.md`,
with a status mark on every result in the vocabulary of the merged statements (*Lean*; *Lean,
finite table*; *on paper*, with the review; *illustration*), in the expository order review
58 recommends (REPLY-58 §6): the problem in one episode; the reference plan and the protected
judgments; the constraint under certainty; why the constraint can permit useful advice; one
decision under uncertainty; the architectural safeguards; why reference trials are needed;
the sequential theorem with its dependency table and the selector form; what the guarantees
leave open; the companion on a listed irreversible event. Each definition says in a sentence
what it means for the adviser and the principal, and each conclusion is followed by "In
words". Change nothing of substance without declaring it. Check the draft against REPLY-58
and say in the report, point by point, where each of its numbered repairs is answered or why
it is not taken. Do not add a section on the logical-inductor programme beyond one paragraph
saying which conditions (section 3 of the draft) such work would have to derive.

Also in the round directory: `README.md`, `CURRENT.md`, `REVIEWS.md` (one row per review 56
to 58: what was put, the verdict on each item, which findings a test recomputes),
`PROVENANCE.md` rows.

**B. Lean.** One new file under `lean/Workspace/Deference/Contrib/` (suggested:
`DesignTheorem.lean`), in the repository's register, `#print axioms` on every theorem, an
inhabitant of each hypothesis package. Edit no existing Lean file; import
`DeconfusingCorrigibility` for `LimsupLE` and restate locally what does not compose, saying
which.

1. **Certainty.** A finite type of plans with an evaluation in `[0,1]`, a violation count, a
   finite family of losses, a reference plan with no violation, `λ > 1`; the admissible set;
   an exact maximiser of `V − λN` over it commits no violation and maximises `V` among
   admissible non-violating plans.
2. **One decision under uncertainty.** In the style of `DeconfusingCorrigibility.Decision`
   (finite states, a credence): the three inequalities of the draft's section 5, and the
   small-risk instance (`λ = 3`, `p = 1/4`, score `1/4`).
3. **The sequential theorem.** Real sequences indexed by `ℕ`; the trial indicator
   `r : ℕ → Bool` and `η ∈ (0,1)`; the two kinds of average; (B1) to (B4) as hypotheses on
   the sequences, (L1) to (L3) with `LimsupLE`; conclusions 1 to 4 of the draft, conclusion 4
   in its positive-part form `limsup Σ_j ω_j (D_j − ξ_j − ζ_j)_+ ≤ ᾱ_*`; the versions of 2 and
   3 without (B4). A statement for an arbitrary selector if it comes at reasonable cost (the
   selector entering as a weight sequence), else the unselected form with the selected one
   marked *on paper*.
4. **Usefulness.** For squared error: the forecast-risk identity; (U0) the exact condition
   `|p − q| ≤ |p_σ − q|`; (U1), (U2); the charged instances of (U3), (U4) and the random
   response (`3/4`, `3/20`, `39/100`, `6/25`); (U5). The mixture lemma for a proper scoring
   loss on a finite outcome type if it goes through at reasonable cost, else *on paper* with
   review 58.
5. **A non-trivial inhabitant** of the sequential package: his plan differs from the
   reference plan, estimates are not exact, trials occur (a deterministic alternating
   indicator with `η = 1/2` satisfies (B4)), and each conclusion is informative.
6. **Why each condition is there**, as declarations where finite: without (L3), an inflated
   forecast of her loss under the reference plan makes a harmful plan admissible with (B1)
   and (L2) holding with no slack (the `4/5` example of `scratch/design_checks.py`); without
   (B1); without (L2); without (B3). Title this "counterexamples when a condition is removed",
   not necessity for alignment.
7. Register conclusion 4 (and conclusion 2 if you present it as a headline) as `lean-proved`
   in `projects/normativity/CLAIMS.md` under ids you choose and mark provisional.

Where something of B will not go through as stated, prove the nearest true statement, say
exactly how it differs, and do not weaken silently. (B5), (B6) and the legitimacy definitions
are statements about an architecture and stay in prose.

**C. Tests.** `run.py` in the round directory (exact rationals, standard library), wired into
`tests/run.py` as the runner convention requires, built from `intake/scratch/`: every figure
of the statement recomputed, each with what it shows; the stationary checks of conclusion 4
and its positive-part form with fixed seeds and stated counts; the gaming example; the
usefulness lemmas and their charged instances. Floating-point illustrations (log loss, the
spherical score) stay out of the runner. `VERIFICATION.md` says what each check verifies and
how to rerun it. Keep the runner's time small.

**D. The record of the program.**

1. `DECISIONS.md`: the dated entry for the rulings of section 1; a second for this round's
   own decisions (agent-decided, reversible, each with its rejected alternative).
2. Attention items through their item nodes. Bring items 150 and 186 to what was delivered
   and say in the report which you take to be answered (an item's status is the maintainer's
   word; item 150's wording predates the present account — say so, do not rewrite its
   history). File open items, each naming the round that would consume it, numbered from the
   first free number with a free `maintainer_order` (check `main` and the open pull request
   #151, whose items are 165 to 167), for: deriving (L1) to (L3) for an adviser that is a
   logical inductor, on declared selectors, for forecasts conditional on the plan assigned
   (this consumes or supersedes items 111 and 176: read them and say which); publication
   safety — a listener response under which publishing his own estimates passes (B1) at each
   episode — and publication usefulness, as two separate targets; a one-off event treated by
   certificates (a departure from the reference plan needs a safety certificate whose
   assumptions apply at the current history; precedent enters only through a stated transfer
   condition); what a good reference plan contains, if it is not already queued; pressure
   (worsening her options) in a setting where each party picks what it estimates best.
3. The merged statements of 3 and 4 December and their `CURRENT.md`: add to each a live
   pointer to this round's statement saying what it adds (the constraint form; the composition
   with the corrigibility theorems), and change nothing else there.
4. **The map.** The headline result(s) as formal results (record, bridge, completeness) with
   improvement claims, placed where the protocol puts a registered result of this line
   (`holds` if not a goal); the definition of non-manipulation as a constraint as a claim node
   beside the existing definition node, with the priced form's node left as it is; task leaves
   for the open items; `work` pointers. Estimates in your own handle's ledger, reasoning on
   content only. Run the checker and commit the three regenerated files.
5. `state/rounds.json` (with `depends_on` the rounds of 3 and 4 December and
   `2026-10-17-post-companion-formalization`), `state/concepts.json`, and the handoff views
   regenerated after the report's list of names. The wiki is not edited, except a
   machine-bound count that a checker requires to match the registry; declare any such edit.

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`; `python3 site/build.py`. Then `REPORT.md`
under `prompts/2026-12-05-design-theorem/` with its attribution block, what was not shown,
the new names (all provisional), and the outstanding maintainer actions. `git add` the report
before running `tests/run.py`. After the last push, wait for every CI check on the pull
request's head to finish (`gh pr checks <n> --watch`) and report each one's final state; a
check still running is not a pass. If a check fails, read its log, fix what is yours to fix,
and say plainly what is not.

## 4. Constraints

- You edit no checker, test or workflow other than the registration of the new runner, and no
  existing Lean file.
- Do not contact any outside model.
- Theorem-bearing Python uses exact rationals.
- Published work is cited by author, year and title. Noggle, *Manipulation: Its Nature,
  Mechanisms, and Moral Status* (2025), by author, title and section only, with nothing of a
  case's content; the case test enters as the figures of the draft's section 9 and nothing
  else (no case text, name or identifier, no coder reply).
- Nothing private enters. People are named as the document needs.
- Every comparison is with the declared reference plan continued from her actual history; no
  sentence compares with a world in which he was never present or never influenced her. The
  reference plan is a parameter; "disclose, ask and wait" is the leading example, not the
  definition. Do not describe the account as one of obedience.
- Claim no more than review 58 allowed: this is a design theorem for reference-relative,
  forecast-constrained non-manipulation and approximate respect for authority. It does not
  implement strict priority of authority under uncertainty; conclusion 1 holds by
  construction; conclusion 4 is an aggregate comparison of two streams of executed plans;
  (L1) to (L3) are assumed; nothing shows a useful adviser is admissible beyond the sufficient
  conditions of the usefulness section; truthful statement is neither necessary nor
  sufficient for a plan to be uncharged.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`). The Lean build outputs in `lean/.lake` were
  copied from an earlier worktree and should need only the new file built.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line
  and no generated-with footer, in commits or in the pull request body. Push to `origin`
  only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Before your last message, write the same text to `/tmp/design-theorem-FINAL.md`. It states,
in this order: the commits and the pull request number; each Lean declaration of B with its
axioms line, the exact form the sequential package took (averages, selector, how (B4) is
stated), and anything of B that would not go through as stated, with the nearest true
statement; the test counts of C; where each numbered repair of REPLY-58 is answered; for D,
each file changed and every node added or changed; each gate's result and each CI check's
final state on the head; every path or declaration named in this prompt that did not check
out; anything you could not do and why.
