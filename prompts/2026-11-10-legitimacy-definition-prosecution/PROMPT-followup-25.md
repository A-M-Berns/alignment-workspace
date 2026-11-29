# Twenty-fifth follow-up: consolidation before the merge of pull request #149

Dispatched 2026-11-29 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-11-10-legitimacy-definition-prosecution-followup-15`, pull request #149) for the
paths named below. Read `AGENTS.md` first; it binds you. The maintainer has ruled (29 November):
pull request #149 is to be merged once the map is up to date and the repository is cleaned up as
needed. This follow-up does that and nothing else: no new result, no change to any definition or
theorem, no new Lean.

## 1. What is wrong now

1. **Restated cases from a book.** The decision of 2026-11-21 in `DECISIONS.md` keeps the
   paraphrases of the cases of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*
   (2025) out of the repository; codings enter by case id. Two one-line restatements of its cases
   (§10.5, the first case; §10.4, the first case) are nonetheless in six files: a line about an
   assistant and a father's promised outing, and a line about priming a man who had decided to
   take a train. Found by `git grep -n -i -E "work-absorbed father|miss the train"`:
   `account/LEGITIMACY_STATEMENT.md`, `account/interpretation/INTERPRETATION.md`,
   `account/interpretation/episodes_core.py`, and `REVIEW-astra-followup-20.md`, `-21.md`,
   `-23.md` in the round's prompts directory. There may be others.
2. **The map and the wiki describe an earlier account as current.** `state/concepts.json` has a
   concept whose blurb gives the account of manipulation as it stood before the statement
   against plain telling (a test by the adviser's gain, twelve earlier statements), and
   `wiki/Legitimacy.md` has a passage to the same effect (near "estimators, which makes a
   mistake measurable"). The frame node `graph/nodes/legitimacy.md` holds this line's items and
   several unregistered results of earlier accounts (`appraisal.*`, `scoring.*`,
   `legitimacy.line3-range`) with no node for the statement that governs.

## 2. Deliverables

Work in this order. Commit and push to `origin` after each.

**A. The restated cases.**

1. Replace each restatement found in section 1.1 with a citation by author, title and section
   and nothing of the case's content. In `episodes_core.py` and `INTERPRETATION.md` the label of
   an episode is a string the runner prints; change the two together and confirm the round's
   `run.py` still passes. In the three review files, which hold briefs verbatim as sent, replace
   the line in place with a bracketed note saying that one line restating a case of the book
   (author, title, section) stood here in the brief as sent, and add one sentence under the
   file's heading saying how many lines were so replaced and on what date.
2. Audit for others. `/Users/anson/hub/scratch/legit-2026-11-20/noggle-bank/part_A.json`,
   `part_B.json` and `part_C.json` hold the paraphrases outside the repository. Use them **as a
   lookup only**: for each episode label in `account/interpretation/` and each line of a brief
   in the round's `REVIEW-*.md` files that describes a concrete case, decide whether it restates
   a case of the book; replace those that do, as above. Copy nothing from those files into the
   repository, and do not name that folder anywhere in the repository.
3. `estimates/CASE_BANK.md` in the round directory is on `main` since before the rule and gives
   one-line descriptions of cases with section references. Do not edit it. Count its rows that
   restate a case of the book and file one *Workspace friction* item in `ATTENTION.md` (through
   its node) saying so, with the count and the rule it predates.
4. A dated `DECISIONS.md` entry, agent-decided, reversible: what was replaced, in which files,
   under which rule.

**B. The map.**

1. In `state/concepts.json`, bring the blurb of the concept for this line's account of
   manipulation and legitimacy up to the present: the statement against plain telling in one
   sentence as `account/PLAIN_TELLING_STATEMENT.md` gives it, its three clauses, that it is by
   his lights, what is proved with it as hypothesis (her choice near her choice after a plain
   telling; the composed statement with the corrigibility result), what it is silent on (change
   in what she values, with the re-description result), and that nothing is registered. Present
   tense, no narration of earlier accounts. Keep the concept's id and edges unless one is now
   false; say which you changed.
2. In `graph/`, file what the frame lacks at level 0, under your model's handle: a claim node
   for the statement that governs (its Statement the definition; its Source the statement page
   and the three Lean files), with the kernel-checked results of `LegitimacyPlainTelling.lean`,
   `LegitimacyReward.lean` and `LegitimacyChoice.lean` filed as formal results in the map's form
   for unregistered kernel-checked work, each with its improvement claim and routes drawn from
   items 150 and 159 to 164. Where a held node states an earlier account of this line as though
   current, correct its Statement to say what the claim is and what its status is, with the
   successor beside it. Estimates in your own ledger with their reasoning, on content only. File
   nothing about what anyone has read, decided privately or will do.
3. `wiki/Legitimacy.md`: you are directed to correct the one passage that describes this
   line's account, so that it states the present account in the page's own register and at
   about its present length. Change nothing else on the page. Keep its links commit-pinned as
   `checkers/wiki_links.py` requires and its bindings true as `checkers/wiki_state_bindings.py`
   requires.
4. Run the plain graph checker and commit the three committed generated files; regenerate the
   state views; build the site (`python3 site/build.py`) and confirm it passes.

**C. The record of the round.** `CURRENT.md` checked against the tree and corrected where it
says something no longer true; `account/LEDGER.md` rows touched by A; `VERDICTS.md`;
`state/rounds.json`; every `PROVENANCE.md`; a section *Twenty-fifth follow-up* in `REPORT.md`,
short. Record the maintainer's ruling of 29 November as a dated `DECISIONS.md` entry, stated as
a rule: pull request #149 is merged after this consolidation, as the record of the account of
non-manipulation against plain telling; work on change in what she values continues on a new
branch.

**D. The pull request.** Update the body of pull request #149 so that it describes the whole
of what the pull request adds, in the template's fields, with the **Model attribution** section
complete; it will be the squashed commit's message. The merge is performed by the dispatching
session after CI; do not merge and do not enable auto-merge.

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`. Regenerate the state views after the report's
list of names and before the last run of `tests/run.py`.

## 3. Constraints

- You edit no checker, test or workflow and no Lean file. Do not contact any outside model.
- Nothing from the book enters but citations by author, title and section. Nothing private
  enters.
- This worktree's hook refuses compound shell commands and heredocs: single commands, longer
  scripts in files under `/tmp`. Python is `~/.local/bin/python3.13`.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`).
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 4. On return

Your last message states, in this order: the commits; how many restatements were replaced and
in which files, and the count for `CASE_BANK.md`; what changed in `state/concepts.json`, in
`graph/` and in `wiki/Legitimacy.md`; each gate's result; anything you could not do and why;
anything you found that should hold the merge.
