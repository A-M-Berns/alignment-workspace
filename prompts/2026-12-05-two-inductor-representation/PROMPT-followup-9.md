# Ninth follow-up: the two-inductor note and the assembled statement corrected after their outside reads

Dispatched 2026-12-07 under the maintainer's standing authorisation, through a Claude Fable 5.2
session, which wrote this prompt. You are the executor. Same branch
(`round/2026-12-05-two-inductor-representation`, pull request #156; merge reserved, not wanted
yet). Write scope as `PROMPT-followup-8.md`. **No Lean statement or proof changes; docstring
wording only** where a docstring says more than its statement (name each such edit in the
report). Read `AGENTS.md`, the earlier prompts and `REPORT.md` here; `RESULT.md`,
`TWOINDUCTOR.md`, `USEFULNESS.md`, `NOCOVERAGE.md`, `EXISTENCE.md` §§1–2 and 6, `REVIEWS.md`;
the Lean declarations you restate (read each at its declaration, not from a register); and in
the round directory `intake/reviews/BRIEF-66.md`, `REPLY-66.md`, `BRIEF-67.md`, `REPLY-67.md`,
`intake/REVIEW66-corrections.md`, `intake/REVIEW67-corrections.md`.

## 1. Why

Two outside reads returned. Review 66 read `TWOINDUCTOR.md`; review 67 read `RESULT.md`, the
assembled statement. Neither found a registered Lean statement wrong (the dispatching session
checked the doubtful ones against the Lean: `Sample.worsening_ge` has the orientations review
66 requires; `Sample.no_gain_silent` has the per-stake hypothesis the prose dropped). Both
found prose that says more than is proved, hypotheses named and not stated, and, most
importantly, that **`RESULT.md` presents three separate protocols as if they were one
adviser**. Review 67's verdict: not yet fit to stand as a self-contained statement; with the
changes it lists, "a clear statement of a substantial conditional research result". This
follow-up makes those changes. It adds no mathematics and claims no composition that is not
proved.

The two corrections files index the replies; where they differ from a reply, the reply
governs. Take a correction only if it is right: where you find a reply mistaken, say so in
`REVIEWS.md` with the reason and do not apply it.

## 2. Deliverables

Commit and push after each lettered deliverable.

**A. `TWOINDUCTOR.md`** corrected by every item of `REVIEW66-corrections.md` (Theorem C with
admissibility of the generated stages as a hypothesis; what her class must contain for P1 and
that membership is a separate lemma; "nothing is assumed of him" narrowed; (K) and rounding;
silence as an aggregate obstruction; the displayed orientations of the one-sided conditions;
"report-orthogonality" in place of pseudorandomness, with the information condition on silent
occasions; item 6 as an average-gain statement with its per-stake hypothesis; P4 descriptive;
the self-reference section; the scope statements). The category-I statement *charge control of
sampled worsening* goes to `RESULT.md` §4.1 or the abstract statement's terms, marked as
assuming nothing of her. The docstring of `TwoInductor.Sample.excluded` reworded to its
statement.

**B. `RESULT.md` rewritten** by `REVIEW67-corrections.md` and review 66's corrections to its
§4.5, §5 and §7. At most 640 lines. Requirements beyond the item-by-item corrections:

1. **Three protocols, stated as three** at the start of §2 and wherever a theorem is stated:
   (i) reference-stretch testing with the restrained rule (T1); (ii) mixed-rule exploration
   among his own plans (U1); (iii) the certified event gate. Each theorem names its protocol.
   Their composition is **not claimed**; the general condition under which a gate or a rule
   may be combined with a theorem is stated; the composition theorem is an open item.
2. **The gap to the corrigibility framework** stated in one paragraph in §1 or §2 and again in
   §7: no legitimacy predicate is defined here (the statement keeps its own terms by the
   maintainer's ruling); `V` is a bounded recorded evaluation; `λ > 1` does not recover strict
   priority; T1 (a) is in terms of his own estimates of the reference plan.
3. **Every hypothesis stated in the document** as a mathematical condition, or defined by one
   line with a pointer for its proof only: the test families and the exploitation criterion;
   admissible stages; the approximation conditions of the lemma (what the Lean assumes of
   floors and meshes); (D), (G), (LB); forecasts by communication; the event certificate.
4. **One status per individual claim** (§4.6), compound rows split; the dependency map (§5)
   corrected row by row, with rows for E1′ and for the pair.
5. Each "In words" line says no more than its conclusion. Read each against its formal
   statement before keeping it.
6. §6 as the reply's nine obligations; §7 with the reply's additions.

**C. The underlying notes** (`USEFULNESS.md`, `NOCOVERAGE.md`, `EXISTENCE.md`, `BALANCE.md`,
`ONEOFF.md`, `REPRESENTATION.md`) wherever they repeat a sentence corrected in B: the same
correction, nothing more. Registry notes and item nodes likewise (notes only).

**D. The record.** `intake/`: the four review files and the two corrections files are already
there from the dispatch. `REVIEWS.md`: rows for reviews 66 and 67, each finding mapped to the
section that answers it or to the reason it was not taken. **File one item** (self-contained,
`ATTENTION.md` through its node): the composition theorem — one adviser running the
reference-stretch protocol, the mixed rule and the gate together, with the eligible episodes,
execution laws, testing events and averages specified, and T1, U1 and the event bound holding
for it; say what each existing result would have to give up. File a second only if review 67's
compatibility obligation for forecasts by communication (B.12 of the corrections) is not
already held by item 189; otherwise amend 189. `CURRENT.md`, `README.md`, `VERIFICATION.md`,
provenance, `state/rounds.json`; map nodes for the new item; the pull request's title and body
brought in line with `RESULT.md` §1 (its ceiling included) with the template's sections kept;
checker run; regenerated files.

**E. Gates and report**, as before; append a section to `REPORT.md` ending with the
**Outstanding maintainer actions** list for the whole pull request, brought up to date (the
merge; the three agent-decided `DECISIONS.md` entries of 2026-12-07; the composition item; the
gap to the framework). After the last push wait for every CI check on the head and report each
one's final state from a fresh `gh pr checks 156`.

## 3. Constraints

As `PROMPT-followup-8.md` §3. No new theorem, no new claim, no change to a statement of
record. The claim ceiling is review 67's: conditional guarantees of different forms for an
adviser with market-derived forecasts, and conditional results for a principal with
market-derived beliefs; **not** a single instantiated design theorem for a corrigible,
non-manipulative and useful adviser. Vocabulary and rulings as before (exploration; pressure
is manipulation, coercion separate; no predicate of legitimacy defined; no comparison with her
unadvised or a world without him; nothing private; no case text).

## 4. On return

Write the same text to `/tmp/twoind-followup9-FINAL.md` as your last message: the commits;
for each numbered item of the two corrections files, applied / not taken (with the reason);
every docstring edited; `RESULT.md`'s line count, section list and its §1 headline and ceiling
verbatim; the item filed; each gate and each CI check's final state on the head; anything in
this prompt or the corrections that did not check out; anything you could not do.
