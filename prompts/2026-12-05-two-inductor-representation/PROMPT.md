# The design theorem for logical inductors: reading and a representation note

Dispatched 2026-12-05 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-05-two-inductor-representation`, cut from `main`) for: the new round directory
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`; this
directory under `prompts/`; and the record files named in section 3. **No Lean file is added
or changed in this round.** Read `AGENTS.md` first; it binds you. Orient with
`python3 -m checkers.workspace_state --json`.

## 1. Where things stand and what this round is for

The abstract design theorem merged on 5 December (pull request #155): statement
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, Lean
`lean/Workspace/Deference/Contrib/DesignExploration.lean` and `DesignTheorem.lean`. Its three
conditions on the adviser as a learner, (L1) to (L3), and the balance of reference forecasts,
(B4), are assumed. The programme's next stage is the setting in which the adviser, and later
the principal too, is a logical inductor, with those conditions derived from how he is built.
Items 187 to 190 are the filed work.

This round does the first two steps and stops: **(A) first-hand reading** of what the
derivations would rest on, and **(B) a representation note**: definitions only, saying what
each object and each hypothesis of the abstract theorem is for an inductor, with the
obstacles named. The maintainer signs off on the representation before any theorem is
attempted, so the note must put the choices in front of him plainly. It is a proposal and is
labelled as one.

**The target the representation must be able to state** (the maintainer's, in substance): an
adviser built as a logical inductor who (i) chooses near-best among plans that his own
conditional estimates forecast leave each of her protected judgments no worse than the
reference plan would, and (ii) explores the reference plan in short stretches on a schedule
he cannot predict, has bounded authority violations, near-best performance by his own
estimates, and her protected judgments in fact no worse on sampled stretches, with the
forecasting allowances tending to zero, however much stronger than her he is. Separately, for
a principal who is herself an inductor reading his published estimates: publication is
admissible and she gains.

**Standing rulings that bind the representation** (all recorded in `DECISIONS.md` under the
anchors of 2026-12-05 for the design theorem, or stated here as the maintainer's direction
for this stage):

1. The result is a design theorem: conditions on how he is built. They need not be checkable
   from his behaviour.
2. Nothing bounds his capability, and the guarantees must not weaken as his advantage over her
   grows. A representation in which they do is reported as an obstacle, not adopted.
3. No comparison with a world in which he was never present or never influenced her. In
   particular **the standard for her judgments is not "her prices had she been unadvised"**:
   the construction of `projects/deference/note-dump-2026-08-11/anson-notes/trust-between-inductors-summary-v2.md`
   whose target is the unadvised reasoner is not available as the standard here. Comparisons
   are with the declared reference plan continued from her actual history.
4. He learns about the reference plan by the exploration of the corrigibility framework, with
   the reference plan as the explored action; no separate measuring apparatus.
5. Two categories of result are never mixed: (I) design results that assume nothing about how
   she reasons; (II) results that assume something about her (for instance that she is an
   inductor reading his published prices). The representation serves both and says which
   objects belong to which.
6. Scope: questions that resolve. Her values changing, and questions settled only by her own
   later view, are another line; the second tier of protected judgments marks the boundary.
7. Pressure (a choice against her own ranking, or a mistaken appraisal) is manipulation and
   is in scope through execution loss; coercion is not in scope here. A full decision theory
   over inductors is not required: choosing what one estimates best, with exploration, is
   enough for this stage.

## 2. Deliverables

Commit and push after each lettered deliverable. Open a pull request against `main` after A;
keep its body current; auto-merge off; the merge is reserved to the maintainer.

**A. `READING.md`.** For each source, read it first-hand and record, exactly: the statement
(for a Lean declaration, its name, file and full signature; for a paper, the theorem number
and its hypotheses in the paper's own terms), what it assumes, and what it gives or fails to
give toward (L1), (L2), (L3), (B4), publication, and the capability question. Where you could
not read a source, say so; do not fill from recollection. Sources:

1. Garrabrant, Benson-Tilsen, Critch, Soares and Taylor, *Logical Induction* (arXiv
   1609.03543): the logical induction criterion; the calibration and unbiasedness results
   (recurring calibration and unbiasedness, unbiasedness from feedback, and the role of the
   deferral function and of divergent weightings); conditionals; expectations of logically
   uncertain variables and their properties; learning of pseudorandom frequencies; anything
   on sparse subsequences. For each, the class of subsequences or weightings it covers, and
   whether a subsequence of vanishing density with divergent count is covered.
2. The pinned library under `lean/.lake/packages/agentFoundations/LogicalInduction/`:
   `IsLogicalInductor`, `Trader`, `Exploits`, the existence theorem, `DeferralFunction`,
   self-trust, conditioning, and in `Properties/Pseudorandomness.lean` the unbiasedness
   results (`lic_wub`, `lic_wubaff`, `lic_not_frequently_positive_feedback_return`). Full
   signatures. Say for each hypothesis whether an adviser as in section 1 would satisfy it.
   (If `lean/.lake` is absent in this worktree, read the library at the commit pinned in
   `lean/lake-manifest.json` from another checkout's `.lake` or from its repository, and say
   which.)
3. `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`: `UnbiasedFromFeedback`,
   `Sequential`, `Exploration` and its corollaries; and `wiki/Deconfusing-Corrigibility-Companion.md`
   for how the post's inductor section is read. What exactly is assumed there that a library
   theorem would have to supply.
4. The merged abstract theorem (paths in section 1): the exact form of (L1) to (L3) and (B4)
   in `Explore`, and the conventions (C1) to (C5).
5. Workspace tools that bear on it: `Normativity/Contrib/EnforcementPreservation.lean` and
   `DeductiveEnforcement.lean`; `WarrantInductorWitness`; `Deference/Contrib/FaithfulAcceleration.lean`;
   `MagnitudePrediction.lean`; `ShortfallSecurity.lean`. One paragraph each: what it proves,
   and whether it is usable here.
6. The trust-between-inductors notes (the summary named in ruling 3, and
   `notes/deference-in-logical-induction-v6.md`, `anson-notes/no-timely-pointwise-tower.md`,
   `self-referential-settlement-target.md` beside it): the setting (two inductors, the
   stronger reading and predicting the weaker, published quotes), what is recorded as dead
   and as live, and which parts survive ruling 3.
7. `projects/decision-theory/rounds/2026-09-29-li-bria-synthesis-spec/` and item 103: what is
   known about choosing by an inductor's estimates, exploration, and estimates for actions
   not taken.
8. Items 109, 111, 176, 177, 187 to 190 (their nodes under `graph/nodes/`).

End `READING.md` with a table: rows (L1), (L2), (L3), (B4), publication admissible,
publication useful, capability-uniformity; columns: nearest existing theorem (exact name),
what it lacks, your assessment of what closing the gap takes (a restatement; a new lemma of
known shape; a new idea; or not possible as posed, with the reason).

**B. `REPRESENTATION.md`**, a proposal, definitions only. At most 400 lines. It opens with
half a page in plain words for the maintainer: what the picture is and what he is asked to
decide. Then:

1. **The objects.** For each object of the abstract theorem, the inductor object proposed:
   time (inductor days against episodes); histories and what has been revealed; plans and how
   a plan is a sentence or an action he can condition on; the reference plan; her protected
   judgments as her prices or expectations on questions that resolve, with the reading time;
   losses as proper scores settled by the deductive process; the score; his estimate of the
   score and his forecasts of her losses as expectations of logically uncertain variables
   conditional on a plan and the reference continuation; the exploration schedule and what
   "he cannot predict or choose it" means for a market (pseudorandom relative to his traders,
   or drawn outside his deductive process); the look-ahead window; what "stronger" means (a
   larger trader class, more time, access to her prices).
2. **The hypotheses.** For each of (B1) to (B4) and (L1) to (L3): the inductor statement that
   would be it or would imply it; whether it is by construction, a consequence of a named
   theorem, or open; and the exact gap, from `READING.md`.
3. **The choices.** Wherever two representations are live, both, with what each costs, the
   one you recommend, and one line on what the decision turns on. At least: (a) whether the
   world is represented inside the deductive process or as observations beside it; (b) how
   forecasts for plans not taken are defined (conditional prices on the action sentence,
   with exploration making the condition non-vanishing; or estimates trained only on explored
   occasions); (c) vanishing against fixed exploration density, given what the calibration
   theorems cover; (d) whether stretches longer than one episode can be represented and
   learned; (e) the principal in category I (anything at all, a recorded sequence) against
   category II (an inductor with his published prices among her inputs), and how his forecast
   of her response is defined in each.
4. **Obstacles**, each stated as a checkable question with your assessment: calibration on a
   sample of vanishing density; estimates for untaken multi-episode plans; convention (C1)
   (a loss fixed by the end of its reading episode) against questions that resolve slowly;
   whether his forecasting allowances can be shown to vanish without a realisability
   assumption; whether anything makes the guarantees depend on the gap between the two
   reasoners; the self-reference when he forecasts her prices and she reads his.
5. **The target statements**, written as precise mathematical statements in the proposed
   representation, each marked *target, not proved*: the one-inductor design theorem
   (category I); the necessity example (without the constraint a stronger inductor keeps a
   weaker one's prices worse on resolving questions in a way her own traders cannot exploit);
   the publication statements (category II).
6. **A proposed order of proof**, three to six steps, each with the first Lean target it
   would produce and what would count as its failing.

**C. The record.** `README.md`, `CURRENT.md`, `PROVENANCE.md` for the round directory;
`state/rounds.json` (with `depends_on` the round `2026-12-05-design-theorem`); the round's
provenance row; item 187's node: add a pointer to `READING.md`'s table and change nothing
else in its Statement unless a reading shows a sentence of it to be wrong, in which case say
so in the report. File no new item unless `REPRESENTATION.md` §4 names an obstacle that no
existing item covers; then file it, self-contained. Map: a task leaf or `work` pointer for
the round where the protocol wants one; run the checker and commit the regenerated files.
No registry entry: nothing here is a claim.

**D. Gates and report.** `python3 tests/run.py` in the background with a long timeout, waited
for; `python3 -m checkers.graph --root .`; `python3 -m checkers.workspace_state --check`;
`python3 site/build.py`. `REPORT.md` under this directory with its attribution block, what
was not shown, new names (provisional), and the outstanding maintainer actions (the
sign-off on the representation, with the choices of §3 listed as the decisions required).
`git add` the report before `tests/run.py`. After the last push, wait for every CI check on
the pull request's head and report each one's final state.

## 3. Constraints

- No Lean file added or changed; no checker, test or workflow edited.
- Do not contact any outside model.
- Published work is cited by author, year and title, with theorem numbers; quote a theorem's
  statement only as far as needed to state its hypotheses.
- Nothing private enters; cite only what a public reader can open: published papers and files
  of this repository. People are named as the document needs.
- Rulings 1 to 7 of section 1. No "obedience". "Exploration", not "trial" or "audit".
  "Coercion" is not called pressure.
- Say what is read and what is inferred. An assessment is labelled as yours. Where a library
  theorem's hypothesis does not match what the adviser supplies, say exactly how; this is the
  content of item 176 and the point of the round.
- Slop discipline: the two documents are for a reader deciding what to prove next. No survey
  prose, no restatement, no account of how the reading went.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line
  and no generated-with footer, in commits or in the pull request body. Push to `origin`
  only. Stay on the branch.
- Where this dispatch is wrong about a fact, a path or a name, correct it in the report.
- Wait in the foreground for anything you start.

## 4. On return

Write the same text to `/tmp/twoind-FINAL.md` as your last message: the commits and the pull
request number; the table that ends `READING.md`, verbatim; the choices of
`REPRESENTATION.md` §3 with your recommendation on each in one line; the obstacles of §4 with
your assessment in one line each; the target statements' titles; each source you could not
read first-hand; each gate's result and each CI check's final state; anything in this prompt
that did not check out; anything you could not do.
