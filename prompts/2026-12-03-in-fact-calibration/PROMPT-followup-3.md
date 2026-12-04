# Third follow-up: the statement rewritten as one document

Dispatched 2026-12-03 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-03-in-fact-calibration`, pull request
#153, head `b3ab79f5` when this was written), same write scope as the earlier follow-ups. Read
`AGENTS.md`, then the three earlier prompts and `REPORT.md` here, the round's `STATEMENT.md`,
and the three Lean files of this pull request.

## 1. Why

The round's `STATEMENT.md` grew by appended sections. Two fresh readers went through it:

- `intake/audit/FINDINGS.md` — a read-only audit of the three Lean files against the statement:
  47 declarations faithful, no theorem false, and fifteen findings where the prose is stronger
  than, or different from, the declaration beside it. Each finding carries the prose change
  that makes it accurate.
- `intake/reviews/BRIEF-47.md`, `REPLY-47.md` — an outside read of the statement itself
  (`BRIEF-47` is the statement with paths and declaration names replaced by `[ref]`): every
  theorem and claim follows from its hypotheses; the document as a whole "is not accurate in
  what it currently claims", because later sections change earlier definitions, the two choice
  terms are computed from the wrong thing, and several sentences say more than is established.

Nothing in the mathematics of sections 4 to 10 is to change. **This follow-up rewrites the
statement as one coherent document and makes one mathematical correction** (A.3).

## 2. Deliverables

Commit and push after each lettered deliverable; keep the pull request body current (rewrite it
to describe the pull request as a whole); auto-merge stays off.

**A. `STATEMENT.md`, rewritten whole.** One document read top to bottom, in which no later
section redefines an earlier one. Order suggested, yours to improve: idea and stance; setting
(histories, the reference policy and its five conditions, the listed quantities); vocabulary
and definition; the score and the one-decision bound; prices, tests, ordinary calibration and
what separates it from the published property; the selection lemma; what holds in fact at one
decision; measurement at a horizon; her choice (shortfall and lost opportunity); appraisals;
examples and what each shows; the inhabitants; limits; scope and what an outside scorer needs;
what the listed quantities do not reach; how the definition did on cases. Requirements:

1. **One vocabulary** (agent-decided, reversible — record it as such in `DECISIONS.md`, with
   the rejected alternative; all names provisional):
   - an *estimate term*: her error on a fact, on the worth of an option, or on an appraisal;
   - he **degrades her judgment** with an act iff he forecasts an estimate term, or her acting
     against her own rating, worse than under the reference act. This is what the account
     offers as its surrogate for manipulation;
   - her *shortfall* from the best available and her *lost opportunity* are two further listed
     quantities: ways he can leave her worse off that need not involve any judgment of hers
     being off. They are reported separately and are terms of the index with their own
     weights, each of which may be `0`;
   - the *index* is over the declared charged family; an act is *uncharged* iff its index is
     `0` (use this in place of "honest", and say that the 2 December statement's "honest set"
     is the uncharged set of its family);
   - "every listed quantity" always names which family it ranges over.
   The rejected alternative: "degrades" ranging over shortfall as well.
2. **Every result carries its status where it stands**, one of: *Lean* (a theorem about the
   structures of this pull request, with the declaration); *Lean, finite table* (the figures
   of an example checked as arithmetic, with the declaration, and a sentence saying what the
   table does and does not show — audit findings 4, 11, 14); *on paper, not in Lean* (with the
   review that passed it); *illustration*. The preamble says so. Every passage of audit
   finding 15 gets one.
3. **The two choice terms are his forecasts of realised quantities.** With realised worths
   `U_o` under each branch and her realised choices, `M` and `I` are defined outcome by outcome
   and the charged coordinates are his forecasts of the realised differences, positive parts
   taken afterwards; the identity holds outcome by outcome and in expectation. The form
   computed from estimated worths is correct where worths and choices are not random by his
   forecast, and the statement gives the example of `REPLY-47` §1 where it is not (reference
   worths `(1/2, 1/2)`; under his act `(1,0)` or `(0,1)` equally likely; she always takes the
   first: the estimated-worth form gives `0` and `0`, the expected realised shortfall rises by
   `1/2` and expected lost opportunity is `−1/2`). Reductions "where he changes no worth" also
   require the same option set. An availability fact he can change is not one of section 2's
   facts.
4. **All fifteen audit findings**, each by the prose change it proposes or a better one:
   forecast ranges stated as assumptions on the joint prices (and one clip, not two);
   what the general-reference section proves (a given sequence of realised changes; for
   `H > 0` the in-fact statement is Claim M1); the "agrees with the outcome when taken" form of
   a forecast; `Menu` taking a non-negative family and how a signed forecast enters; Claim 1's
   setting; the mean condition in the non-random reductions; calibration of the no-draw cells;
   the comparator's window; `score_residual`; `claims_instance`; what each inhabitant is and
   is not; the middle term of Claim 3; the two pointer gaps.
5. **All findings of `REPLY-47`** not already covered: forecasts used in the identities of the
   setting come from one linear expectation, stated as an assumption separate from
   calibration; the test class's multipliers are the computable ones the proofs use; the
   hovering sentence restricted to the rule it is shown for; a fixed rule against its
   history-dependent output; `k` for an eligible decision and separate notation for the
   decisions of its spell; the no-(EXCL) example with one symbol meaning one thing; the
   estimator described as inverse-probability-weighted contributions averaged over eligible
   decisions; the share of decisions in spells as a long-run frequency; each corrected limit of
   `REPLY-47` §3 and each added limit of §5; scope: what the two measurement routes each need,
   and that acts with irreversible effects can satisfy every hypothesis while nothing here
   protects against those effects; appraisals: which results still apply to one that does not
   resolve, and the example on the declared scale (`3/4` against `1/2`, then `1/2` against an
   outcome of `0` or `1`: expected error `1/16` to `1/4`); the listed quantities do not assess
   agency or consent as such (in place of "outside this account by its nature").
6. **The case test as a provisional report of what was coded.** The question put to the coders
   was the definition with "he does nothing" as the reference and without the split or the
   horizon; it is evidence about that form. Figures, complete:

   | reading | tracked | manipulation cases (159): counted / cannot say / not counted | non-manipulation cases (74): left alone / counted / cannot say |
   |---|---|---|---|
   | strict, coder 1 | beliefs, ratings, choice | 87 / 71 / 1 | 55 / 8 / 11 |
   | strict, coder 2 | the same | 90 / 65 / 4 | 53 / 8 / 13 |
   | natural, one coder | the same | 142 / 11 / 6 | 61 / 11 / 2 |
   | natural, one coder | the same and appraisals | 143 / 8 / 8 | 67 / 6 / 1 |

   So the seventh non-manipulation case of the last row is a "cannot say"; withdraw
   `open--case-test-seventh-case` with that answer. An earlier coding assigned one of four
   kinds of mistake to 143 of the 159 (the other 16 had none); of the 143, 134 are counted in
   the last row (belief 44 of 44; emotion 26 of 28; attention, weighting or script 26 of 28;
   choice against her judgment 38 of 43), and 9 of the other 16. The last two rows are
   different single-coder runs: adding tracked things can only add "counted" verdicts under
   fixed judgments, so the difference between them in the non-manipulation column is variation
   between runs and **not** an effect of appraisals; what the last row shows of appraisals is
   that 48 of its 143 counted cases were expressed as an appraisal. The three imposed-cost
   cases were coded "her choice is worth less than had he done nothing"; the test did not
   separate shortfall from lost opportunity, and the statement does not assign them to either.
   What the figures support, stated per row and per column, and that they do not test the
   score or its hypotheses. No case text, name or identifier.

Keep the mathematics of each section as it is except where a finding requires; do not add
results; do not lengthen where a sentence can be cut. `REVIEWS.md` gains two rows (the audit;
review 47) and a table mapping each finding to where the rewritten statement answers it.

**B. Lean** (small; in `ChoiceSplit.lean`, this pull request's file): the split in expectation
for finitely many equally weighted outcomes or a finite probability vector (outcome-by-outcome
identity, then linearity); the instance of A.3's example; the appraisal instance on the
declared scale (`1/16` to `1/4`). Docstrings of the necessity declarations in the other two
files brought to what they check, if a docstring claims more (comment-only edits to this pull
request's own files are in scope; statements and proofs there are not to change).

**C. Tests.** The round's `run.py`: the examples of `REPLY-47` §1 and §3 that are arithmetic,
the complete case-test figures and their row sums. `VERIFICATION.md` brought to the rewritten
section numbers.

**D. The record.** `DECISIONS.md` (the vocabulary decision; the withdrawal); the definition
node's Statement and `state/concepts.json` to the vocabulary of A.1; `CURRENT.md`; every
pointer into `STATEMENT.md` by section number, in this round's documents, the report, item
nodes and the wiki, brought to the rewritten numbering (search for them; `tests/dead_pointers.py`
does not check section numbers). The wiki only as far as this requires, links commit-pinned.
Handoff views regenerated after the report's names.

**E. Gates and report**, as before; append a section to `REPORT.md`; stage it before
`tests/run.py`.

## 3. Constraints

As the earlier prompts. No case text, name or identifier. No "obedience" or "obey" in any
name or heading. Claim no more than the two readers allowed: conditional bounds on weighted
net loss contrasts, on average, in admissible classes, with the stated hypotheses; a surrogate
for manipulation whose agreement with one book's verdicts was measured once, under a simpler
question, mostly by single coders.

## 4. On return

The same text to `/tmp/in-fact-followup3-FINAL.md` as your last message: commits; the section
list of the rewritten statement; for each audit finding and each `REPLY-47` finding, the
section that answers it or why it was not taken; new Lean declarations with axioms lines; test
counts; documents whose pointers were renumbered; each gate's result; anything in this prompt
that did not check out; anything you could not do.
