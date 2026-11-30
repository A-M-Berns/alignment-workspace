# Change in what she values, and her record

Round `2026-11-29-value-change-and-her-record`. It rests on the round
`2026-11-10-legitimacy-definition-prosecution`, whose `account/PLAIN_TELLING_STATEMENT.md` is
the statement of legitimacy against plain telling. That statement is silent on change in what
she values; this round records two formulations that were tried on it and not kept, and a
proposal with what was found of it. **`CURRENT.md` says where each part stands.** The
definition `Problem.Legit` is as it was.

The report is `prompts/2026-11-29-value-change-and-her-record/REPORT.md`. All names are
provisional.

**Verdict.** PROPOSAL-TESTED — two formulations of change in what she values are recorded as tried and not kept, the second with an outside review checked finding by finding; her record is stated as a proposal with six fixtures and each of six weaknesses as a theorem or an instance; the first consequence of joining it to the statement is false as worded, the nearest true statement is kernel-checked with an instance for each of four hypotheses, and the criterion as worded reproduces none of the three positions it was to reproduce in full, while a test on the ground alone reproduces two. Nothing registered; every component open or a living note.

## Run

    python3 run.py          # the counts of CASE_TESTS.md, the instances behind REVIEW-astra-22.md, the declarations the documents name
    python3 run.py --json   # the same as data

Under a second. Exit nonzero when a coding parses to nothing or does not cover the fifty-five
cases, when a number or a status in a document is not the one computed, when a table the
runner reads is empty, or when a document names a Lean declaration its file does not declare.
Python 3.9+ standard library; exact rationals; no network. `tests/run.py` hands over to
`run.py` so the repository-level runner finds it. The Lean, from `lean/`:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.LegitimacyAdmissible` (it
imports `LegitimacyRecord`), and the same with `LegitimacyOwnValues` (in CI, the `lean` job).
