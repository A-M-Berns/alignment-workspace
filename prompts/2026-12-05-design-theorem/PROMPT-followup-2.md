# Second follow-up: the statement corrected after its final read, shortened, in one vocabulary

Dispatched 2026-12-05 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-05-design-theorem`, pull request
#155, head `a745c1f0` when this was written), same write scope as `PROMPT-followup.md`. Read
`AGENTS.md`, then the two earlier prompts and `REPORT.md` here, the round's `STATEMENT.md`,
and `intake/reviews/BRIEF-60.md` and `REPLY-60.md` in the round directory.

## 1. Why

`REPLY-60` is an outside read of the rewritten statement (`BRIEF-60` is the statement with
identifiers and paths replaced by `[ref]`). Its verdict: the inequalities of section 7 are
sound and need no change; the statement is not yet fit to be fixed as the target because of
inconsistent descriptions of the earlier normalisation, overstated interpretations, worked
examples whose stated assumptions do not give their conclusions, and unstated conventions.
Its counterexamples were rerun and hold (`intake/scratch/review60_checks.py`). The maintainer
has asked that the statement also be shortened and that the earlier vocabulary ("trial") be
removed where it remains. **No theorem changes. This follow-up is prose, definitions'
wording, small exact checks, and the record.** The maintainer is showing this pull request to
a collaborator: the statement must read as a finished document.

## 2. Deliverables

Commit and push after each lettered deliverable. Auto-merge stays off.

**A. `STATEMENT.md`, corrected and shortened.** Target: at most 600 lines, with no result,
hypothesis, limit or status removed.

1. **Every correction of `REPLY-60` §1 and every row of its §2 table**, by the replacement it
   proposes or a better one. In particular:
   - *Conventions, stated once in the setting* (agent-decided, reversible; record them in
     `DECISIONS.md` with the rejected alternative): (a) a protected loss is determined by
     conduct up to the end of the episode in which it is read, and may be revealed later
     within a delay bounded uniformly in episodes (this is what the rolling windows already
     force; the alternative, re-indexing so that a window covers later conduct, is item 193);
     (b) the assignment of an episode is not announced: she observes only the conduct, and
     the reference plan's conduct is the same wherever it runs; (c) a type's loss is `0` when
     absent, and a forecast is the forecast of that variable under each intervention, `0`
     only when absence is established under every compared intervention; (d) `V_k` is her
     evaluation at the episode's declared deadline under the declared rule; (e) the
     companion's event is one whose occurrence is observed.
   - *Ranges*: `H`, `N_max` natural numbers, `δ ≥ 0`, `ε_k ≥ 0`, `\bar ε` finite.
   - *Section 7.5*: one consistent account. Read `DesignTheorem.lean` and say which holds:
     `η` is a fixed parameter in the denominators (then call it a design parameter, not a
     long-run share) or a limiting frequency is assumed. State the weighted masses, the
     bounded-sequence comparison `|⟨x⟩^{his} − ⟨x⟩^{A}| ≤ ‖x‖_∞ |κ − 1|`, and nothing more.
     Move it to an appendix.
   - *Tiers* made disjoint: tier 1, the scoring standard does not depend on her later
     evaluative endorsement; tier 2, it depends on it at least in part.
   - *Execution loss*: `r` is a cardinal score whose spacing is a normative choice; `B` finite
     and nonempty; a change of ranking is not penalised as such and gives zero loss only when
     the response maximises the ranking used for scoring; the time at which the ranking is
     recorded (before or after a threat) is part of the protected object.
   - *Pressure and coercion*: the replacement paragraph of `REPLY-60` §4, keeping the
     maintainer's terminology ruling and the placeholder ruling; coercion that removes a
     reserved power is within the authority count of the combined theorem, so "outside the
     loss constraint", not "outside this theorem".
   - *Usefulness*: the section title "Usefulness: what is shown and what it costs"; the floor
     with the slack (`Δ > ε_k`); "plans forecast no worse on every coordinate are admissible"
     in place of "accuracy is never excluded"; some overshoots are uncharged (report `7/10`
     at `q = 3/5` against a reference `1/2`); the random-response example with the response
     independent of the fact in his joint forecast; W1 with a fair prior and a symmetric
     channel of accuracy `π` (and the instance of `REPLY-60` where accuracy `3/4` gives value
     `5/6`, as the reason the assumption is stated); W2 with its protected rating-error loss
     written out; W3 labelled a continuous model with the finite-grid value; the gap between
     the best plan and the best admissible plan is at most `1` under (B3), and no bound
     tends to zero with the excluded plan's forecast degradation; Pareto efficiency permits
     other allocations with the same forecast vector.
   - *Necessity*: the sequence counterexample to conclusion 4 without (B4) (even episodes
     A-starts with loss `9/10`, odd episodes R-starts with loss `1/10`, both plans alike);
     "the instance attains the stated bounds at these values" in place of any claim that no
     constant can be lowered; the first-round figures `3/8` and `9/4` either given with the
     formulas and parameters that produce them or cited to the declaration without a claim
     the reader can check on the page.
   - *Coverage (section 10)*: an effect is charged when it produces a positive forecast
     difference against the reference plan in a protected coordinate within the window.
   - *Drift*: a controlled process with intervention kernels; forecast differences that equal
     or upper-bound the true differences suffice; the counterexample lies outside the main
     theorem's settlement convention.
   - *Balance (section 7.1)*: the coin is independent of the information before assignment,
     conditionally on it; selection starts at `k = 1`.
   - *Illustrative figures without their models* (`7/20` against `7/4`; `7/5`; `17/320`,
     `57/320`; `39/100`): give the model in two lines, or cut the figure and cite the check.
     "Drift" names one thing; the cumulative quantity gets another word.
   - *Case figures*: say what the 30 cases outside the two verdict categories are, from the
     figures already in the statement or `intake/`; if that cannot be said from the
     repository, say so in one sentence. "The figures describe these coders' application of
     the definition to these descriptions."
   - *Symbols*: distinct letters for the available plans and the sampled A-starts, for the
     evaluation range and the framework's parameter, for policy and signal accuracy, for the
     three uses of `Q`, for ranking and reference indicator. `H` is the maximum lag; a stretch
     has `H + 1` episodes.
2. **Cuts**, following `REPLY-60` §5: one opening statement of scope; "for him / for her"
   pairs kept only where they expose a distinction; the reference-continuation convention
   stated once; declaration names and statuses in one result ledger (a table: result, status,
   declaration) in place of per-sentence marks, with a status still attached to every result;
   one list of limits; the comparison with the first-round form, the provenance of reviews,
   and the case figures as appendices; review numbers and item numbers out of the running
   text of sections 1 to 12 and into the appendices and `REVIEWS.md`. Keep: the proofs of the
   certainty proposition and of section 7; the warning that (B4) does not establish balance
   of histories or of counterfactual losses; the distinction between the record's integrity
   and influence on what is recorded; the separation of asymptotic conditions from the
   companion's lifetime budget.
3. `REVIEWS.md`: a row for review 60, and a table mapping each numbered item of its §1 (by
   section), §3 and §6 to where it is answered or why it was not taken. Its proposed title is
   not taken (ruling 8 and the maintainer's wording of the result stand); say so.

**B. One vocabulary.** "Trial" and its relatives go from: the docstrings and comments of
`DesignTheorem.lean` (comments only: no name, statement or proof changes; "exploration
indicator", "exploration parameter `η`"); the notes of the two first-round registry entries
in `projects/normativity/CLAIMS.md` (notes only; the statements of record do not change); the
Statements of the two first-round results' map nodes (bump `version` where a Statement
changes); `VERIFICATION.md`; `README.md`; `CURRENT.md`. Completed records keep what they said:
`REPORT.md` sections 1 to 8, `PROMPT.md`, the `REVIEWS.md` rows for reviews 56 and 57, and
`intake/`. Docstrings of `DesignExploration.lean` that describe W1, W2, W3 are brought to the
corrected descriptions of A (comments only).

**C. Tests.** The round's `run.py`: the checks of `intake/scratch/review60_checks.py`; the
sequence counterexample without (B4); the finite-grid value of W3; the models behind any
illustrative figure kept. `VERIFICATION.md` to the new section numbers.

**D. The record.** `DECISIONS.md` (the conventions of A.1, agent-decided); every pointer into
`STATEMENT.md` by section number brought to the new numbering (this round's documents, item
nodes, the registry notes, the wiki only so far as a pinned pointer requires);
`state/rounds.json` if the follow-up is recorded there; handoff views regenerated after the
report's names. **The pull request description**: keep the section headed "Context: where
this sits" exactly as it is, word for word; bring the other sections to what this follow-up
changed; finalise it before the last CI wait.

**E. Gates and report**, as before; append a section 10 to `REPORT.md`; stage it before
`tests/run.py`; wait for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT-followup.md` section 3. In addition: no new theorem and no change to any Lean
statement or proof (if a correction seems to need one, stop short and say so in the report);
no new item; do not lengthen where a sentence can be cut; the claim ceiling is `REPLY-60`'s:
a conditional, pathwise theorem connecting admissibility, sampled forecast residuals and
observed average losses, with a score-based bound on authority violations; it does not
establish a generally non-manipulative or generally useful adviser.

## 4. On return

Write the same text to `/tmp/design-followup2-FINAL.md` as your last message: the commits;
the statement's line count and section list; for each blocking item of `REPLY-60` §6 the
section that answers it; which of the two readings of `η` the Lean supports; what was cut;
each file whose vocabulary changed; test counts; each gate's result and each CI check's final
state on the head; anything in this prompt that did not check out; anything you could not do.
