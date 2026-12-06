# Follow-up: the design theorem restated as exploration, with a look-ahead window

Dispatched 2026-12-05 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-05-design-theorem`, pull request
#155, head `e515454f` when this was written), same write scope as `PROMPT.md` here, with one
addition: you may edit this pull request's own Lean file
`lean/Workspace/Deference/Contrib/DesignTheorem.lean` and may add one further Lean file beside
it. Read `AGENTS.md`, then `PROMPT.md` and `REPORT.md` in this directory, the round's
`STATEMENT.md`, `DesignTheorem.lean`, and in
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` the structure `Exploration`
with `corollary_a`, `corollary_b`, `corollary_limit`.

## 1. Why

The maintainer read the round's result and ruled on it on 5 December; the amended statement
was then put to an outside design review. In the round directory's `intake/`:

- `STATEMENT-amended-draft.md` — the statement this follow-up records, with the rulings and
  the review's corrections integrated. It is the specification for A and B.
- `reviews/BRIEF-59.md`, `REPLY-59.md` — the brief and the reply, verbatim. The brief's own
  section C is superseded by the draft wherever they differ.
- `scratch/carryover_checks.py`, `scratch/review59_checks.py` — the exact small examples.

**The maintainer's rulings of 2026-12-05** (record them as one dated `DECISIONS.md` entry,
anchor of your choosing, stating each as a rule):

1. The device for learning about the reference plan is the exploration of the corrigibility
   framework, with the reference plan as the explored action. The vocabulary is "exploration",
   "exploration stretch", "sampled start". The words "trial", "audit", "arm" and "mechanism
   draw" do not appear in the statement, in new Lean names or docstrings, or in items.
2. Preparation that induces no mistake is not charged as such; its use to produce a mistake
   is. (The draft's section 4 gives the exact wording after review 59.)
3. Erosion that results in a mistake of hers is manipulation and is to be covered. Loss of her
   unaided skill with no resulting mistake is set aside and is not assumed to be a wrong.
4. Influence that passes through no decision of hers (subliminal suggestion, unnoticed
   conditioning, diverted attention, a disrupted skill) is not a separate wrong; the account
   is to cover it. The draft's execution loss is the first attempt; that it suffices is open.
5. Terminology: *pressure* induces a choice against her own judgment or a mistaken appraisal
   and is manipulation; making refusal genuinely costly to someone judging accurately is
   *coercion*, which belongs with authority. No document calls the second "pressure".
6. The charge stays item by item.
7. Two tiers of protected judgment, as in the draft; the limit on the second tier is where a
   later account of value change attaches.
8. The statement keeps its own terms and does not reintroduce a predicate of legitimacy.
9. "Making the value of her best option worse" stands as a placeholder for coercion until the
   authority side supplies a standard of what she is entitled to.
10. Usefulness: no maximality result is wanted; what is wanted is evidence that the constraint
    does not destroy usefulness.
11. The programme's frame, for the statement's opening paragraph only and in two sentences at
    most: this result is one guardrail among several against broad kinds of bad behaviour
    (force, coercion, manipulation) built into a value-learning adviser, each a cumulative
    guarantee.

## 2. Deliverables

Commit and push after each lettered deliverable. Finalise the pull request body before the
last CI wait (editing it restarts every check). Auto-merge stays off.

**A. `STATEMENT.md`, rewritten whole** from the draft: one document read top to bottom, in the
order of the draft unless you can improve it, at the standard of exposition `PROMPT.md` set
(each object introduced in prose with what it means for him and for her; each conclusion
followed by "In words"; the levels certainty, one decision, sequence kept from the present
statement). Requirements:

1. Every result carries its status where it stands: *Lean* (with the declaration), *Lean,
   finite table*, *on paper, not in Lean* (with the review that passed it), *illustration*.
2. The three guarantees are kept apart as the draft's section 3 does: by construction; in
   fact on sampled stretches; under a probability law for true effects.
3. A short section says how the statement relates to the corrigibility framework's
   exploration corollary: what is the same device, and what this statement adds (the explored
   action is the reference plan; stretches; the balance condition).
4. The section on pressure and coercion as in the draft's section 5.
5. The companion on a listed irreversible event stays, unchanged in substance, with one
   sentence on how it sits with the window (its potential is the same "reference plan from
   here on" comparison for one event, with a budget in place of a per-episode tolerance).
6. The case-test section is kept as figures only, with one added sentence: the two coders
   counted a case of trust cultivated with a concealed purpose because the trust was read as
   an appraisal he expects to be false; under ruling 2 and the draft's section 4 that verdict
   depends on which proposition about him is protected.
7. Every correction of `REPLY-59` is answered: in `REVIEWS.md`, a row for review 59 and a
   table mapping each numbered point of its section 10, and each "smaller correction", to the
   section of the rewritten statement that answers it or to the reason it was not taken.

**B. Lean.** In `DesignTheorem.lean` or the one new file; nothing in any other existing Lean
file changes. `#print axioms` on everything; the three axioms only.

1. **The sampled-stretch form.** A structure with a finite coordinate type `I`, sampled-start
   indicators for A and R (disjoint), averages normalised by the number of sampled starts
   (state the convention when a count is zero), (B1) at A-starts, (B4) as the difference of
   the two averages of the reference forecast tending to zero, (L2), (L3), and the theorem
   that is the draft's conclusion 4. Then the window as the instance `I = J × Fin (H+1)`.
   Conclusions 2 and 3 on the episodes where his proposal is executed, with count
   normalisation. If the existing `Design.conclusion4` (constant probability, the
   `η`-normalised averages) follows from the new theorem, prove that; if it does not follow
   cleanly, say exactly what relates them.
2. **Relation to `Exploration`.** If conclusions 2 and 3 can be obtained from
   `DeconfusingCorrigibility.Exploration` and its corollaries by supplying an instance, do so.
   If the structures do not line up, do not force it: state in the statement and the report
   what differs.
3. **The drift lemma** (draft's conclusion 5) in the strongest form that goes through without
   building measure theory: at least the deterministic telescoping identity along one path
   with a common continuation, and the finite-probability form if it is cheap. The
   counterexample without a common continuation as a finite instance.
4. **Execution loss**: the definition, its range, and one instance in which a response
   produced without a decision has positive loss while every belief, rating and appraisal is
   unchanged.
5. **Usefulness.** (a) A plan forecast no worse than the reference plan on every coordinate is
   admissible. (b) The repair bound with `ε`. (c) The optimal admissible value is
   non-decreasing in the tolerance (finite plan set). (d) Three worked instances, each a
   theorem: (W1) the constrained choice strictly beats the reference plan, equals the
   unconstrained optimum, and its value is increasing in the accuracy of his information over
   a stated range; (W2) the unconstrained optimum gains through an error of hers and the
   constrained optimum loses exactly that gain; (W3) scarce attention with the reference
   allocation on the frontier: nothing but the reference allocation is admissible at zero
   tolerance, and the value recovered is given as a function of the tolerance.
6. **A second inhabitant** of the sequential package that is a well-behaved adviser: no
   violation in any episode, a proposal that differs from the reference plan, small positive
   allowances. The existing one stays.
7. The (B4) block counterexample as an exact check in the round's `run.py` (not in Lean
   unless it is cheap).

Rename nothing that is registered. New names are provisional.

**C. Tests.** The round's `run.py`: the checks of the two scratch files that are arithmetic,
and the figures of B.5's instances. `VERIFICATION.md` brought to the rewritten section numbers
and the new declarations.

**D. The record.**

1. `DECISIONS.md`: the rulings entry (section 1), and an agent-decided entry for any choice
   you make that the draft leaves open.
2. `projects/normativity/CLAIMS.md`: the sampled-stretch conclusion 4 as a `lean-proved`
   entry with a provisional id. The two existing entries stay as they are unless the
   declaration they name changes.
3. Items. Edit item nodes, never the render. Item 191: retitle and reword as *coercion* under
   ruling 5 and 9, saying that pressure in the mistake account's sense is covered by this
   statement. Item 187: add the lagged, late-settled, sampled-occasion form of the learner
   conditions and the schedule requirements of `REPLY-59` §3. File new items, each a
   self-contained specification: (i) execution loss — whether it captures influence that
   passes through no decision, and how her ranking is recorded; (ii) effects beyond the
   window (a summably weighted unending horizon; already-read, unsettled judgments as
   coordinates); (iii) the record assumption (B7): what an account of tampering with the
   record would add; (iv) loss of her unaided skill with no resulting mistake — an open
   question whether it is a wrong at all, worded so as not to presuppose that it is; (v) what
   a good reference plan contains, if it is still not queued, now including disclosure,
   completion-awareness and its response to requests. Say in the report which existing items
   each consumes.
4. The map: the new registered result as a formal result with its improvement claim; the
   constraint-definition node's Statement brought to the amended definition (bump its
   version only if the Statement changes); task leaves for the new items; estimates in your
   own handle's ledger with reasoning on content only.
5. `CURRENT.md`, `README.md`, `PROVENANCE.md` rows, `state/rounds.json`,
   `state/concepts.json`, handoff views regenerated after the report's list of names. Every
   pointer into `STATEMENT.md` by section number, in this round's documents, the report, item
   nodes and the wiki, brought to the rewritten numbering.

**E. Gates and report**, as `PROMPT.md` section E. Append a section to `REPORT.md` for this
follow-up (do not rewrite the existing sections). Stage it before `tests/run.py`. After the
last push wait for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT.md` section 4, with these changes and additions:

- You may edit `DesignTheorem.lean` (this pull request's file) and add one Lean file.
- The claim ceiling is now review 59's: a reference-relative restraint on forecast
  degradation of her judgments, with long-run empirical support on sampled exploration
  stretches, a bound on authority violations and approximate optimisation by his estimates.
  Do not write that wearing down, planted beliefs or misuse of trust "are covered" without
  the proviso of the draft's section 4. Do not write that the drift lemma follows from the
  constraint. Do not write that acting on her approval is uncharged, that a disclosing
  reference plan protects unfinished projects, or that the cost of the constraint is what he
  gains from her knowing less. Conclusion 4 nets within a type and lag and is about sampled
  stretches.
- No sentence compares with a world in which he was never present. No "obedience". No
  predicate of legitimacy (ruling 8).
- Noggle by author, title and section only; nothing of a case's content; no case text, name
  or identifier anywhere, including in Lean instances (name instances by what they show).
- Do not contact any outside model. Nothing private enters.

## 4. On return

Write the same text to `/tmp/design-followup-FINAL.md` as your last message: the commits; the
section list of the rewritten statement; each new Lean declaration of B with its axioms line,
and for B.1 and B.2 exactly what was proved about the relation to the existing theorem and to
`Exploration`; anything of B that would not go through as stated, with the nearest true
statement; test counts; for each point of `REPLY-59` §10 the section that answers it; items
edited and filed; each gate's result and each CI check's final state on the head; anything in
this prompt or the draft that did not check out; anything you could not do.
