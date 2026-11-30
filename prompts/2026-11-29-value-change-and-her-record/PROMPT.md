# Change in what she values, and her record: what was tried on 29 November, and a join to state and test

Dispatched 2026-11-29 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-11-29-value-change-and-her-record`, cut from `main` at `a15c9c1a`) for a new round
directory `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/`, new
Lean files under `lean/Workspace/Deference/Contrib/`, and the record files named below. Read
`AGENTS.md` first; it binds you. Orient with `python3 -m checkers.workspace_state --json` and
read `CURRENT.md` and `account/PLAIN_TELLING_STATEMENT.md` of the round
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`, which is
the record of the account of non-manipulation against plain telling (pull request #149, merged).

This round has three parts: a record of what was tried on 29 November and did not hold; a
proposal with fixtures; and a research part, where a failure with its smallest case is as much a
deliverable as a theorem. **The definition `Problem.Legit` is not changed, and no clause is
added to it.**

## 1. Where things stand

The statement against plain telling is silent on change in what she values
(`Problem.absorb_legit`). The maintainer's positions of 29 November, to be recorded as a dated
`DECISIONS.md` entry, each stated as a rule and none quoted:

1. What the merged statement lacks is the difference between what she really values and her
   estimate of it.
2. What her real values *are* is left open as a research disposition; the reasons line of the
   program is where an account of it is to be looked for.
3. A change in what she values that he plainly tells her of, and that she then goes ahead with,
   is hers.
4. Bringing her unannounced to something through which she finds she values it: the only fault
   is the concealment.
5. Where there is no fact about which of several things she would come to value, steering her
   to one is no fault if he says what he is doing and a concealment if he does not (held
   tentatively).

Three things were then tried, in scratch.

**(i) A rule by decision and report** ("version C"): the plain-telling test at each decision of
hers; a change in her valuing he brings about is hers if she decided it under conduct passing
that test, or if he reported it early and she ratified it or could reverse it; a second variant
with a protected core. Two blind coders on the 52 literature cases of
`account/LIT_CASES.md` in the earlier round plus three cases from Ammann's post on legitimate
value change: no source contradicted; of 15 cases a source faults, 8 and 11 agreed; of 6 a
source accepts, 1; the two variants gave the same verdict on every case, because no story
contains a report.

**(ii) Real values inside the definition** ("version D"): her rating a sum over features of her
estimate of her own weight times her view of the fact; his forecasts including her real weights
under each of his options; "astray" extended to her estimate of her own values; a new clause
"changed" (her real values other than plain telling would have left). Mathematics, typechecked:
her rating is within a two-part residual of her rating after a plain telling and of her real
weights on his views; if at every step his conduct leaves her real values where telling would,
they follow the all-telling path; with a tolerance per step the gap grows by that tolerance per
step, attained. Blind test on the same 55 cases under two readings of "real values" (what she
would value on acquaintance; what she values now): no contradiction; the readings differ on
three to five cases per coder; neither reading is right as it stands (the first passes
engineered exposure, the second contradicts position 4). An outside adversarial review (fresh
session, empty folder, read-only) then found: an undefined quantity decides legitimacy (one
feature, the same beliefs, self-estimates, ratings and choices, opposite verdicts according to
how he files the movement); plain telling has no independent standing as an anchor for change in
values, and with each clause checked against every plain telling, two tellings that leave
different values make every unasked conduct fail; the over-time result treats her current real
values as the whole state, so conduct that changes something else now and her values later
passes every step; the waiver by asking has no conditions; tolerances need units; and "changed"
is an addition to the account of manipulation as influence by way of a mistake, not an instance
of it. The dispatching session judges each of these right.

**(iii) Her record** (a proposal): her real values are the *holding of her assessed past* in the
sense of `lean/Workspace/Normativity/Contrib/PrecedentConstraint.lean`, `PrecedentHolding.lean`
and `AssessedConduct.lean`: the priority among sets of reasons fixed by decisions on her record
together with her own assessment of each. Six cases written as case bases and checked against
those files' theorems, all as predicted beforehand: giving up a want with nothing new cited is
forbidden by her holding and declining on a ground of a new kind is permitted; with no
precedent each of two decisions is permitted and either settles the other; with a record of
passing something up, taking it is forbidden, so it cannot be filed as something she valued all
along, but any ground of a new kind reopens it; a reversal she assesses adequate with nothing
new cited leaves her record with no consistent priority, and the same reversal on a ground of a
new kind passes, so that capture and a change of heart are one case base; a choice she was
pressed into and assesses a shortfall leaves her conduct inconsistent with her holding and her
holding as it was.

**The join to be stated and tested** (the dispatching session's conjecture): a ground she cites
is one of her views, and the merged statement's second clause already constrains her views. So:
*a ground is admissible when it entered at a decision where his conduct satisfied the
statement; a change in what she values is hers when every ground it cites is admissible and her
record stays rationalizable.* This is the criterion of Kolodny, "Preference Change for
Objectivists" (draft for the NYU Colloquium in Legal, Political and Social Philosophy, 1 October
2026; cite as a draft), that a change pass through her non-manipulated judgment about reasons,
with "non-manipulated" read as the merged statement and "judgment about reasons" as her record.

## 2. Inputs

In `/Users/anson/hub/scratch/legit-2026-11-20/` (outside the repository; cite it nowhere in the
repository but in this prompt):

- `vc3/`: `FORMULATION_C.md`, `PREDICTIONS.md`, `coded_C_1.json`, `coded_C_2.json`,
  `score_C.py`; `FORMULATION_D.md`, `PREDICTIONS_D.md`, `coded_D_1.json`, `coded_D_2.json`,
  `score_D.py`; `CASES_MORE.md` (the three added cases). `CASES.md` there is the 52 cases of
  `LIT_CASES.md`.
- `worked/OwnValues.lean`: the mathematics of (ii).
- `review-1123/BRIEF22.md`, `REPLY22.md`: the outside review of (ii).
- `holding/PREDICTIONS.md`, `holding/HoldingCases.lean`: (iii).

## 3. Deliverables

Work in this order. Commit and push to `origin` after each. Open a pull request against `main`
after the first push and keep its body current; auto-merge stays off and the merge is the
maintainer's.

**A. The round and its record of what did not hold.** The new round directory with its
`README.md`, `CURRENT.md` and `REPORT.md`, a `state/rounds.json` record with `depends_on` the
earlier round, and `PROVENANCE.md` rows. In it:

1. `CASE_TESTS.md`: versions C and D as they were put to the coders, the predictions written
   beforehand, and the scores, each number recomputed by a runner (`run.py`, exact arithmetic,
   wired into `tests/run.py` as the repository's runner convention requires). Codings enter as
   the coders' categorical answers keyed by case id, as in the earlier round; the words a coder
   wrote beside an answer stay outside. Say plainly what the tests do not show: no
   contradiction is weak evidence where most answers are "depends".
2. `REVIEW-astra-22.md`: the brief and the reply verbatim, with a table of each finding, what
   was checked of it and how, and whether it holds.
3. `lean/Workspace/Deference/Contrib/LegitimacyOwnValues.lean`: the mathematics of (ii) in the
   repository's register, `#print axioms` on every theorem, an inhabitant of each hypothesis
   package. Its header states what the review showed: the path result assumes her current real
   values are the whole state, and give the two-step instance in which each step leaves them
   where telling would and she ends elsewhere. Do not present "changed" as a clause of the
   statement.

**B. Her record, as a proposal with fixtures.** `HER_RECORD.md` in the round directory, and
`lean/Workspace/Deference/Contrib/LegitimacyRecord.lean` importing
`Workspace.Normativity.Contrib.AssessedConduct` and `LegitimacyChoice.lean`:

1. The six cases as fixtures with what each shows, and the dictionary from the objects of the
   statement (her options, her views, what she does) to a case (`Case`, `AssessedAct`): state
   it as definitions, not prose, and say what it leaves to be supplied (which reasons were in
   play, their kinds, who records them).
2. For each weakness the dispatching session listed, an instance or a statement that it is not
   one: any ground of a new kind permits a contrary decision; the order in which she meets
   decisions shapes her holding (`merged_discord` is the nearest existing result); her later
   verdicts are bound only where her past speaks; the holding is an order and gives no
   magnitudes (state the set of weightings that rate every recorded case as decided, and what
   the bounds of `LegitimacyOwnValues.lean` give when quantified over it); overruling is not
   modelled; a record with a cycle has no holding and there is no approximate notion.
3. How this stands to `VocabularyAct.Licensed` (a new kind of consideration as a change of
   vocabulary) and to the queued question `open--broken-commitment-bars-or-accounts`: say
   whether a reversal with nothing new cited is the same question in this model, and add what
   you find to that queue entry without deciding it.

**C. The join, as research.**

1. Define, in Lean, a decision of hers as both a `Problem` (with his conduct and a plain
   telling) and a case she would set under each (the grounds of what she does as she views
   them, against the grounds of what she passes up). Define *admissible* for a ground.
2. **First consequence.** State and prove, or refute with the smallest case: if his conduct
   satisfies the statement and what she would do after a plain telling is permitted by her
   record, then what she does under his conduct is permitted by her record. The dispatching
   session expects this to be **false** as worded when two kinds of ground are in play (her
   views between the telling's and his on each ground can put the case she sets below a
   precedent that neither endpoint is below; the shape of the offsetting exception of `gap`),
   and true for one kind of ground or under a no-offsetting hypothesis. Find out. Give the
   nearest true statement and its necessity witnesses.
3. **The criterion on the six cases.** With *admissible* as defined, show on fixtures what the
   criterion says of: a reversal on a ground that would not have survived a plain telling; a
   reversal on a ground reached under legitimate conduct; a reversal with nothing new cited.
   Say which of positions 3 to 5 of section 1 it reproduces and which it does not.
4. **What it leaves.** At least: a change of heart citing nothing new; who records the grounds;
   his choice of which decisions she faces. For each, an instance.

**D. The record of the program.** A dated `DECISIONS.md` entry for the positions of section 1
and one for this round's own decisions (agent-decided, reversible, each with its rejected
alternative). Attention items through their nodes for what C leaves, each naming the round that
would consume it. Map nodes at level 0 under the frame `legitimacy-against-plain-telling` or a
sibling frame of it (choose and say why): the proposal as a claim, the kernel-checked results
as unregistered formal results with improvement claims. Estimates in your own ledger with
reasoning on content only. `state/concepts.json`: add or amend a concept only if the map has
none for her record; no change to the concept for the merged statement beyond a link. The wiki
is not edited. The friction item F13 and the other queue entries are left as they are.

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`; `python3 site/build.py`. Regenerate the state
views after the report's list of names and before the last run of `tests/run.py`.

## 4. Constraints

- You edit no checker, test or workflow other than the registration of the new runner that the
  runner convention requires (if that registration is itself a specification path, say so and
  stop short of it), no existing Lean file, and nothing in the earlier round's directory.
- Do not contact any outside model.
- Theorem-bearing Python uses exact rationals.
- Cases of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025) are cited by
  author, title and section only, with nothing of a case's content. The fixtures of B and C are
  abstract (reasons of kind 0, 1, 2); do not dress them as cases from any book.
- Nothing private enters. People are named as the document needs.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`). The Lean build outputs in `lean/.lake/build`
  were copied from the earlier worktree and should need only the new files built.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Before your last message, write the same text to `/tmp/value-change-round-FINAL.md`. It states,
in this order: the commits and the pull request number; for C.2, whether the statement as
worded is a theorem or has a counterexample, the smallest case, and the nearest true statement
with its hypotheses in plain words; for C.3, what the criterion says of each of the three
reversals; what C.4 found; each weakness of B.2 as instance or non-issue; each gate's result;
every declaration or path named in this prompt that did not check out; anything you could not
do and why.
