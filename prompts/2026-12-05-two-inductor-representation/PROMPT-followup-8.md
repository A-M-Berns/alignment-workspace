# Eighth follow-up: corrections from review 65, and the assembled statement of the result

Dispatched 2026-12-07 under the maintainer's standing authorisation, through a Claude Fable 5.2
session, which wrote this prompt. You are the executor. Same branch
(`round/2026-12-05-two-inductor-representation`, pull request #156; merge reserved, not wanted
yet). Write scope as `PROMPT-followup-7.md`; **no Lean file is added or changed** except a
docstring pointer if a section number moves. Read `AGENTS.md`, the earlier prompts and
`REPORT.md` here; every document of the round directory (`REPRESENTATION.md`, `READING.md` §10,
`EXISTENCE.md`, `BALANCE.md`, `ONEOFF.md`, `USEFULNESS.md`, `NOCOVERAGE.md`, `TWOINDUCTOR.md`,
`REVIEWS.md`, `CURRENT.md`); the headers and main theorems of the Lean files of this pull
request (`CalledOffBet`, `CalledOffLearner`, `CertifiedGate`, `InductorUseful`, `WeightedBet`,
`NoCoverageGeneral`, `TwoInductor`); the merged statement
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`; and
`intake/reviews/BRIEF-65.md`, `REPLY-65.md`, `intake/REVIEW65-corrections.md` in the round
directory.

## 1. Why

Seven follow-ups have put the pieces of the inductor result in place, each in its own
document. No single document states the result. The maintainer wants the two-inductor setting
complete and stated at the standard of the corrigibility framework's exposition: every object
introduced in prose with what it means for him and for her, every theorem followed by "In
words", what is assumed named, limits stated. This follow-up writes that document. It adds no
mathematics. Before it, the corrections of the latest outside review are applied.

## 2. Deliverables

Commit and push after each lettered deliverable.

**E0. Corrections from outside review 65** (first, as its own deliverable).
`intake/REVIEW65-corrections.md` lists them with replacement statements, taken from
`REPLY-65`; where the two differ the reply governs. Apply every item to `USEFULNESS.md` and
`NOCOVERAGE.md`. In particular: §3 of `NOCOVERAGE.md` no longer claims a bound on the
difference of the two environments' event probabilities; nothing is called the weakest
assumption (two sufficient certificates are stated: a bounded probability of an unsound charge,
and a bound on the expected cumulative amount of undercharging; necessity only for the
surgery-closed and cap-defined classes); the information-interface assumption of the kernel
form is stated and named as where a substantive embeddedness assumption enters; precedent is an
ex ante bound; the deterministic examples are kept as arithmetic illustrations and the random
constructions added; the sharper usefulness bound `(1 − p) ε̄ + p c0` is proved on paper from
the decomposition the reply gives, or named as unproved. `REVIEWS.md`: a row for review 65 and
its findings mapped to sections. Registry notes and item nodes that repeat a corrected sentence
are corrected too (notes only; no statement of record changes).

**A. `RESULT.md`** in the round directory: the assembled statement. At most 520 lines. No new
mathematics: every statement is one already in the round's documents or Lean, cited to it.
Order:

1. *What this is*, in at most ten lines: one guardrail, against manipulation, among several
   (force, coercion, manipulation) built into an adviser that learns what its principal
   values; each guarantee cumulative; the result here is for an adviser whose beliefs are a
   market, and then for a principal who is one too. The headline in one sentence, with its
   ceiling.
2. *The setting*: he and she; episodes; plans (a communication and an act); the reference plan
   and its parts; what is protected (the four kinds, two tiers) and what is charged (the
   window); the record he reads; his market and the test traders; the outside randomness
   (exploration stretches of the reference plan; exploration among his own plans with the label
   assigned after the score settles); the catastrophe gate. Each object with what it means for
   him and for her.
3. *What is built in* (his rule) and *what is assumed of the record* (one table: assumption,
   what it says, where it is used).
4. *The theorems*, each as: hypotheses; conclusion; "In words"; status. In this order:
   - **T1** the three inequalities (learning): authority, performance by his estimates, her
     judgments in fact on sampled stretches.
   - **E1′ and balance**: existence of a market the test traders do not exploit, for every
     causally generated record; fairness from the coin.
   - **The listed one-off event**: the bound with a certified charge (and the two forms of
     certification error); the negative result without coverage; that being a market does not
     help; where the embeddedness assumption enters.
   - **Usefulness**: on samples with one estimate and the mixed rule; the ask-first family;
     the limit (a communication he never tries).
   - **The principal as a market** (set apart under its own heading, every hypothesis about
     her marked): the pair and its existence; P1; T2 as far as proved; P4.
   Status is exactly one of: *Lean* (declaration, registry id); *Lean, at sequence level*
   (with which hypotheses are proved on paper); *on paper* (with the reviews that read it and
   what they did not check); *open* (with the item).
5. *The dependency map*: one table, conclusion against hypotheses, and one paragraph on what
   rests on paper proofs.
6. *What a designer would have to supply* (the nine-standards question of feasibility, one
   line each): the reference plan; the protected judgments and their scoring; the record's
   settlement and reading; the coin; the charge certificate for the listed event; the menu.
7. *What it does not say*, one list: coercion; the second tier and any change of her values;
   effects beyond the window; rates and finite times (except the one-off bound and forecast
   restraint); a single episode; that the protected judgments capture what she has reserved,
   or that an admissible menu contains useful plans; communications he never tries;
   comparisons with a world in which he was absent or always did otherwise; the link to a
   logical inductor in the library's sense (the test traders' efficient computability in its
   encoding) and existence in Lean; the embeddedness cost of the charge certificate and of the
   kernel interface; what no outside reviewer has read.
8. *Where each thing is*: a table of documents and Lean files.

Write it so that a reader who knows the corrigibility framework and logical induction, and has
read nothing else here, can state the result and its limits after one reading. Sentences that
do no work are cut. No account of how the work went.

**B. The record.** `REPRESENTATION.md`: a pointer to `RESULT.md` at its head and nothing else
changed there unless E0 requires. `README.md`, `CURRENT.md` (the round's verdict in the forms
`AGENTS.md` allows), `VERIFICATION.md`, provenance; `state/rounds.json`; items whose pointers
should name `RESULT.md`; the wiki only if a gate requires a bound number. **The pull request's
title and body rewritten to describe the pull request as a whole**, from `RESULT.md` §1 and §4,
with the template's sections kept and, if a section headed "Context" is present, kept word for
word. Checker run; regenerated files.

**C. Gates and report**, as before; append a section to `REPORT.md` that ends with one
**Outstanding maintainer actions** list for the whole pull request (the merge; every
agent-decided choice of the follow-ups, by `DECISIONS.md` anchor, in one line each, for his
review: plans as a communication and an act; the mixed rule with the label assigned after the
score; the charge-certificate form; the direct stake and access for the principal; any
other). After the last push wait for every CI check on the head and report each one's final
state from a fresh `gh pr checks 156`.

## 3. Constraints

As `PROMPT-followup-7.md` §3. Claim ceiling for `RESULT.md` §1: a conditional, pathwise theorem
connecting his forecast restraint, the calibration of his forecasts on sampled occasions and
her recorded losses, with a bound on authority violations, a usefulness comparison on sampled
actual histories, a certified bound on a listed one-off event, and first results for a
principal who is a market; it does not establish a generally non-manipulative, corrigible or
useful adviser. Vocabulary: exploration, never trial or audit; pressure is manipulation,
coercion is separate; no predicate of legitimacy; no "obedience". Published work by author,
year, title; Noggle by author, title and section only; nothing of a case's content.

## 4. On return

Write the same text to `/tmp/twoind-followup8-FINAL.md` as your last message: the commits; E0
item by item; `RESULT.md`'s line count and section list, and its §4 status table verbatim;
anything two documents of the round said inconsistently and how you resolved it; each gate and
each CI check's final state on the head; anything in this prompt that did not check out;
anything you could not do.
