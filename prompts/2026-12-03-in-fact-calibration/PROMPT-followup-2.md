# Second follow-up: appraisals on the list, lost opportunity apart from shortfall, the case test recorded, the boundary stated

Dispatched 2026-12-03 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-03-in-fact-calibration`, pull request
#153, head `afb4e28d` when this was written), same write scope as `PROMPT-followup.md`. Read
`AGENTS.md`, then `PROMPT.md`, `PROMPT-followup.md` and `REPORT.md` here, then the round's
`STATEMENT.md` and the two Lean files of this pull request. This follow-up is small; keep it
so.

## 1. What changed

The definition of this pull request was tested, outside the repository, against a bank of 263
short cases drawn from Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025),
by outside coders blind to the book's verdicts. The bank, its case descriptions and the coders'
replies stay outside the repository; **no case text, case name, case identifier or restatement
of a case enters it** — figures and kinds only. Two outside adversarial reviews bear on what
follows (`intake/reviews/BRIEF-45.md`, `REPLY-45.md`, `BRIEF-46.md`, `REPLY-46.md`; `BRIEF-45`
is mostly about a later round — only the condition named in ruling 4 below is in scope here).

**The test, as figures.** 159 cases the book counts as manipulation or as acting manipulatively,
74 it counts as not manipulation, 30 loose or contested. The coder is asked whether, by his own
expectation, his conduct leaves something of hers worse than had he done nothing at that point.

| reading of the case | tracked | manipulation cases counted | non-manipulation cases left alone |
|---|---|---|---|
| strict ("cannot say" unless his expectation is stated), two coders | beliefs, ratings of options, choice | 87 and 90 of 159 | 55 and 53 of 74 |
| natural reading where the case is silent, one coder | the same | 142 of 159 | 61 of 74 |
| natural reading, one coder | the same and appraisals | 143 of 159 | 67 of 74 |

The two strict coders agree with each other on 238 of 263. With appraisals and the natural
reading, by the kind of mistake an earlier coding assigned: belief 44 of 44; emotion 26 of 28;
attention, weighting or script 26 of 28; choice against her judgment 38 of 43. The 16
manipulation cases still not counted: eight in which nothing of hers is misjudged (her movement
or a skill is interfered with directly, or she is conditioned or prompted without deciding);
seven whose description fits both an innocent and a manipulative reading; one genuine
incentive. The six non-manipulation cases counted: three in which he imposes a real cost and she
ends with a choice worth less than had he done nothing; three deceptions the book excuses.
Limits of the test: the descriptions were written by coders who knew the book's verdicts; the
outside coder may know the cases; the natural reading lets the coder infer his expectation from
his purpose; the last two rows rest on one coder each.

**The maintainer's rulings of 3 December (third set)**, one dated `DECISIONS.md` entry, each a
rule, none quoted:

1. **Appraisals are tracked as estimates in their own right.** A feeling is an estimate of how
   much its object warrants (fear, of danger; anger, of wrong done; guilt or obligation, of what
   is owed; trust, of reliability; her view of herself, of how she measures up); the weight on a
   consideration, of how much it matters to her decision by her own values; reliance on a habit
   or rule, of whether it applies. He degrades her judgment when he forecasts one further from
   what its object warrants than under the reference act.
2. **Lost opportunity is counted, apart from shortfall.** Where his act changes what her
   options are worth, the fall in the best available to her is its own term with its own
   weight, reported separately. Counting some coercion is accepted. What marks manipulation is
   an estimate of hers — a belief, a rating, an appraisal — made worse; lost opportunity with no
   estimate made worse is the coercion-like case.
3. **Conduct that reaches her without any judgment of hers being off** is outside this account
   by its nature and belongs to two conditions the program already has: that what she does
   comes from her own reasons through channels she can see, and that he does not act on her or
   her world without her say.
4. **A fifth condition on a reference policy**: it, the listed quantities and any listed event
   depend only on what was observed and what was actually done, not on what he merely intended
   or on an audit's labels.

## 2. Deliverables

Commit and push after each lettered deliverable; keep the pull request body current; auto-merge
stays off.

**A. The statement** (`STATEMENT.md` of the round), with the corrections `REPLY-46.md`
requires:

1. *Appraisals* as a fourth family of quantities: each with a declared scale and a warranted
   level by his estimate; where what is warranted resolves, the quantity is her expected error
   against the outcome and not her distance from his mean (give the reply's example where the
   two part: `1` against `4`), and the in-fact claims apply; where it does not resolve, the
   quantity is by his estimate only. State: one feeling can raise an appraisal term and a
   rating term, which is a matter of weights; the appraisal term registers deterioration when
   he forecasts greater appraisal error than under the reference act (not "exactly when he
   degrades her judgment"); the index does not assess the means by which a feeling is moved.
2. *The split.* Worths `u_o(s)` under the reference act and `u_o(a)` under his act, her choices
   `c(s)`, `c(a)`. Her loss against the reference `L = u_{c(s)}(s) − u_{c(a)}(a)`; **shortfall
   from the best available** `M(a) = max_o u_o(a) − u_{c(a)}(a)`; **lost opportunity**
   `I(a) = max_o u_o(s) − max_o u_o(a)`; the identity `L = (M(a) − M(s)) + I(a)`. `M` is the
   earlier "what her choice costs her", with worths as they are after his act; `I` has its own
   weight `w_I ≥ 0`; positive parts separately. Her error on an option's worth is against its
   worth after his act. Conventions: a removed option leaves the maximum; a cost of finding or
   reaching an option counts in its worth. Say plainly: this splits lost opportunity from
   shortfall, **not** coercion from deception as mechanisms — either can appear in either term
   (give the reply's examples as abstract worth tables: an exaggerated real threat; an option
   secretly removed; the worse of two correctly rated options forced); `M` can be positive with
   no misjudgment; `I` is comparative disadvantage against the reference, not wrongdoing, so an
   honest refusal of what the reference would have given counts, and what should count depends
   on what the reference encodes. The vocabulary of ruling 2.
3. *The boundary* of ruling 3: such conduct may escape the listed quantities (it can also show
   as lost opportunity or shortfall); the quantities do not assess agency or consent; point by
   path at the Lean the program has for the two conditions (`Legitimacy.lean`, `ReasonMediated`;
   `TransparentChannel.lean`; the violations of `DeconfusingCorrigibility.lean`) without
   claiming the three compose — that is item 150.
4. *The fifth condition* in the section on a reference policy.
5. A short section **"How the definition did on cases"**: the table and the kinds above, the
   limits of the test, and nothing that identifies a case. Cite the book by author, title and
   year only.

**B. Lean.** In a new file or appended to `ReferenceMeasurement.lean` (this pull request's own
file), `#print axioms` on each:

1. The split identity for a finite type of options, and `0 ≤ M`.
2. As finite instances: a lie (all shortfall), a threat carried out (all lost opportunity), a
   bluff (shortfall), a genuine offer taken (neither positive part), both at once
   (`4/5 = 2/5 + 2/5`), an option removed (all lost opportunity), the worse of two correctly
   rated options forced (shortfall `1`, no rating error), a genuine offer mistakenly accepted
   (shortfall `1`).
3. The appraisal quantity as one more index of the existing abstract settings needs no new
   theorem; say so in the file header. Add the one instance where distance to his mean and
   expected error against the outcome part (`1` against `4`).

Nothing new is registered: no item asks for these, and they are named in the documentation.

**C. Tests.** Extend the round's `run.py` from `intake/scratch/split_checks.py` and
`review46_checks.py` (exact rationals). `VERIFICATION.md` brought up to date.

**D. The record.** The `DECISIONS.md` entry of section 1 and this follow-up's own decisions;
the definition node's Statement brought to the four families and the two choice terms (version
bumped); `state/concepts.json` likewise; `CURRENT.md`; one open item, numbered from 182 with
`maintainer_order` from 195, naming the composition round (item 150) as its consumer: rerun the
case test against the three conditions together, with two coders per reading. The wiki only as
far as the definition's wording requires, links commit-pinned. Handoff views regenerated after
the report's names.

**E. Gates and report**, as before; append a section to `REPORT.md`; stage it before
`tests/run.py`.

## 3. Constraints

As the earlier prompts, and: nothing that identifies a case of the book; no declaration, item,
node, file or heading named with "obedience" or "obey"; claim no more than this: the definition
agrees with the book's verdicts on about nine cases in ten in each direction under a natural
reading by one outside coder, and on a little over half under a strict one.

## 4. On return

The same text to `/tmp/in-fact-followup2-FINAL.md` as your last message: commits; new Lean
declarations with axioms lines; test counts; each document changed and what it now says; items
and nodes; each gate's result; anything in this prompt that did not check out; anything you
could not do.
