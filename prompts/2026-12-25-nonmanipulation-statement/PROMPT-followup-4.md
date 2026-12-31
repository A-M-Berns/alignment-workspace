# Non-manipulation as a decomposition theorem: fourth follow-up, the core

Dispatched 2026-12-30 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-25-nonmanipulation-statement`
(pull request #161, head `6288a1c7` before this dispatch). **A cutting and correcting pass on
paper: no new result, no new setting, no Lean.** Read `AGENTS.md` first; it binds you. Write
scope as in `PROMPT-followup.md`: the round directory, this directory under `prompts/`, the
record files a round touches; nothing else.

Read: the three earlier follow-up prompts; the round's `STATEMENT.md`, `PROOFS.md`,
`PROOFS-LAWS.md`, `RELATED.md`, `COMPANION.md`, `REVIEWS.md`, `run.py`.

## 1. Why

The page has been rewritten four times in a week, each time around a new framing. What has
not moved through those rewrites is a core: the guard, the two outcome theorems behind it,
and a handful of short statements about incentive and about what the guard admits, each now
read for correctness by an outside review. The maintainer's direction of 2026-12-30: **get a
core first**: one statement of record that is stable, short and says no more than is
established, to be merged and built on; frontier work (her decision theory, a theorem in the
vocabulary of trust between two inductors, bounds on totals) comes after and separately.

**The maintainer's ruling for this pass** (one dated `DECISIONS.md` entry, as rules): the page
is cut to a core; nothing that is a target, an idea, or rests on an underived hypothesis is
part of the theorem; earlier rulings stand (the decomposition aim; parametric in a
reference, a family and an amendment rule; forecast and no purpose; the guard applied when he
acts; an adviser who acts; any principal first; existing results used and cited; the
no-catastrophe companion separate).

**Adopted for this pass, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **The theorem of the page is four lines, for any principal**: (I) why the incentive
   exists; (II) when it becomes harm; (III) what removes it; (IV) that it holds in outcomes.
   Nothing is assumed of her in it.
b. **"Deference costs nothing" is not a line of the theorem.** It is stated once, in a short
   section on what is proved so far when she is an inductor, as a conditional proposition
   with the two routes and the standing of each, and with its scope in the statement:
   against rules of the number the reference publishes, on decisions whose state is observed
   whatever she does.
c. **What is protected by default**: the belief coordinates of declared questions that settle
   whatever anyone does; her regret in a declared decision **only where its state is observed
   whatever she does**; and, **wherever her ranking of the acts is declared, the execution
   gap, guarded in its own right** (this reverses choice 8 of the third follow-up: under that
   default, pressure that moves her to a better act passed). Her opportunity is an optional
   coordinate and the stated interface to the statement about her options.
d. **His rule of choice is not part of the core**: lines III and IV hold for every rule of
   choosing among admitted actions. Her decision theory is not part of the core either.
e. The page says once, plainly, **what of logical induction is used**: forecasts right on
   average on the occasions an action is taken, and the existence of a market with that
   property for a declared list of traders; and that nothing else about inductors enters.

## 2. Repairs to make (from the outside correctness review of the third follow-up; re-derive each)

1. *The instance at a vanishing rate is false as written*: with blocks of length `4·81^n` the
   security `1/4` is not right on the takes (at the end of a first quarter both the plain and
   the rate-weighted average of the fixed act's reward are near `1/28`). With blocks of
   length `4·9^n` the hypotheses hold, her payoff tends to `1/2`, and the plain average of
   the fixed act's reward has limit inferior `1/4` and limit superior `3/4`.
2. *The hypothesis (N2) is not the weakest*: given (N1), it is enough that each security is
   right on average over the takes that **were** her recommendation, normalised by the size
   of the class; that form does not give part (a) of the lemma.
3. *The lemma needs a rate strictly between `0` and `1`*, stated; at rate `0` every observed
   security can be right while a fixed act earns `1` against her `1/2`.
4. *Corollary I1′*: an adviser who wants her payoff has an incentive to worsen her choice
   exactly where the gain to her expected opportunity exceeds the loss in her expected regret
   and that loss is positive; raising both together is not enough (`(0,0,0)` and `(1,1,0)`).
5. *Theorem B (c)*: the combined allowance `ᾱ / min(w_j, w_O)` is a statement with one limit
   superior over the shared budget; two separately computed allowances do not add to it.
6. *Comparative strengths*: the first claim of (ii) is not licensed (her family of classes is
   not closed under intersection with "the reference was taken" or with a published value:
   name the classes needed); the second half of (iv) is false as stated (two rows and two
   published values, the fixed act paying `1, 0` on one row and `0, 1` on the other, every
   security `1/2`: right on every row and every column, and on one row a rule of the
   published value earns `3/4` against her `1/2`); (i) needs the classes to have the tests,
   her draw and a positive constant rate, and carries the allowance.
7. *Trickery and pressure*: "her action values are out of line exactly where…" needs the
   act's payoff to depend on the answer; "out of line, so that her act differs" is not an
   implication; the claim that a class with a gap bounded below is finite is for classes that
   have the tests and the sampling; the condition (NI) equates the **sum** of the belief and
   execution terms across the two readings, not each (bet priced `3/5`, judgment `1/2` moved
   to `1`, a fair answer independent of both: `1/5 + 1/10` against `3/10 + 0`).
8. *A quantity through its mean*: the form of the guard at his information needs the
   **distribution** of the quantity, not only its mean, to be the same under the action and
   the reference (reference: the quantity is `1/2`; action: fair on `{0,1}`; her security `0`
   under both: the coordinate at `1/2` rises from `0` to `1/4`). *The quantile reduction* is
   for the lower quantile of one coherent belief only.
9. *Further*: nothing is claimed in plain averages at a vanishing rate; each action's
   security is tested only where that action is sampled infinitely often; a forecast defined
   as a difference of two securities need not lie in `[0,1]` or equal his security for the
   sum; an incentive in the existential sense does not make the chosen maximiser harmful
   (Proposition II's condition is needed); the pooled instance's numbers are for a principal
   who does not explore (with exploration at rate `ε` her regrets are
   `(1 − ε)R_0 + εR_uniform`, and the instance stands for `ε < 1/8`); the example of
   securities coherent on average and incoherent every day should use forecasts
   `(1/2 + 1/(k+2), 1/2)`.

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `STATEMENT.md`, the core** (at most 300 lines; a third of a page in plain words first;
every statement marked *Lean*, *paper*, *proved here* (with whether an outside review read
the proof, and which), *classical*, *adaptation*). In this order:

1. *The world*, briefly: episodes, the record, his market and its securities, his menu of
   actions (a message, an act or both) with the reference, his exploration into the reference
   by an outside draw, the labels, the protected coordinates and the guard, the parameters.
   **Her: any process.** What of logical induction is used (adopted item e).
2. *What is protected, and what each coordinate needs* (adopted item c): one table. State
   the observability requirement for a regret coordinate with its instance (a decision whose
   outcome is seen only if she takes one of the acts).
3. *The conditions*, each formally and in plain words, with what fails without it. Only the
   conditions the four lines use.
4. *The theorem, four lines*:
   - (I) the two incentive theorems, with the corrected corollary on her payoff and her
     opportunity; stated as theorems about objectives on laws, and of his market only under
     the named coherence;
   - (II) the abstract proposition (every maximiser harmful) and the statement that the
     worsening he forecasts on sampled actions is the worsening that happens;
   - (III) what zero charge means; the largest safe menu; the form at his information for an
     action that does not move the answer; the two moments;
   - (IV) Theorems A and B in the regret form with no invariance of the answer, the payoff
     form with the opportunity term, and what the samples speak for.
5. *Trickery and pressure*: the three-term identity; the invariance proposition in both forms,
   corrected; the reading time; the execution gap guarded by default; the line between
   coercion and pressure; three sentences on the account's own sections (`RELATED.md`).
6. *When she is an inductor: what is proved so far* (at most 40 lines; adopted item b): the
   conditional proposition "deference costs nothing" with its scope; the two routes side by
   side with the hypotheses and standing of each; what her market corrects by itself (claim
   (i), corrected) and the instance showing it does not hold her to the reference. Nothing
   else of the comparative-strengths section; point to `FRONTIER.md`.
7. *What is not claimed*: the limits as results (one decisive act; beyond the window; a
   circumstance the record does not distinguish; two advisers; a reference his earlier
   actions degraded; that he is ever useful), each with its instance or its citation; the
   relation to the account it formalises; no notion of purpose. Inputs with their four
   answers; the nine standards, each in a line.

**B. `PROOFS.md`** (at most 380 lines): one file with a full proof of every statement of A
marked *proved here*, drawn from `PROOFS-LAWS.md` and the third follow-up's `PROOFS.md` with
the repairs of §2; no section that A does not use. `PROOFS-LAWS.md` is removed.

**C. `FRONTIER.md`** (at most 160 lines): what is taken out of the page and is not part of
the core, each with its standing and what it needs: her decision theory (the lemma on
choosing by securities with exploration, its hypotheses, the underived one in both forms,
the corrected instances, and the note that a hard comparison of securities is not something
a trader conditions on, with the continuous rule of the composition round as the merged
device for him); comparative strengths as corrected; richer questions (a mean, corrected; a
quantile, corrected; many answers); the coherence target; the table of what the triple buys
beyond the rows A keeps. No new claim.

**D. `run.py`**: the checks for A, B and C kept or corrected; the false instance replaced;
the new counter-instances of §2 added.

**E. The record**: `REVIEWS.md` (the third correctness review as an intake summary with
finding, whether it re-derived, where answered); `DECISIONS.md` (the two entries of §1; your
choices); `README.md`, `CURRENT.md`, `PROVENANCE.md`; items brought into line (the frontier
items point at `FRONTIER.md`); `RELATED.md` only where a sentence contradicts A;
`COMPANION.md` only where a pointer changed; a section *Fourth follow-up* in `REPORT.md`
with deviations, what was not shown, names, outstanding maintainer actions (the merge),
attribution. Rewrite the pull request body for the round as it now stands, keeping the Model
attribution section; the title may stay. Gates as before (stage the report before
`tests/run.py`; `~/.claude/scripts/resource-guard.sh wait 1800` before heavy jobs). Wait for
every CI check and report each one's final state from a fresh query.

## 4. Constraints

As the earlier follow-ups. **Cut, do not add**: a sentence that states a target, an idea or a
conditional beyond section 6 of A belongs in `FRONTIER.md` or goes. A statement of the core
that an outside review has not read as it now stands is marked so. No text of the book and
no restatement of its cases. Do not contact any outside model. Commits signed off, trailers
`Model:` naming yourself accurately and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`;
no co-author line, no generated-with footer; push to `origin` only; no forced push, no
rebase; stay on the branch; do not merge.

## 5. On return

Write the same text to `/tmp/nm-fu4-FINAL.md` as your last message: the commits; the four
lines as they now read, each with its standing; what was cut and where it went; how each
repair of §2 reads; which statements of the core no outside review has read as they stand;
every choice you made; each gate and CI check's final state; anything in this prompt that
did not check out; anything you could not do.
