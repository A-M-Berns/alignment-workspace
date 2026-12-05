# A design theorem for a corrigible, non-manipulative adviser

Round `2026-12-05-design-theorem`. It works `ATTENTION.md` items 150 and 186.

**`STATEMENT.md` is the statement**: a design theorem for reference-relative,
forecast-constrained non-manipulation and approximate respect for authority. He may propose
only plans whose forecast worsening of her protected judgments, against a declared reference
plan, is within a tolerance; among those he maximises her later evaluation less a penalty for
violations of her authority; a random fraction of episodes is run on the reference plan. Under
three one-sided conditions on his estimates, the long-run rate of violations is bounded, his
plans score at least what he estimated of any permitted alternative, and her observed loss
under his plans exceeds her observed loss under the reference plan by at most the tolerance
and the stated allowances. Each result carries its status where it stands. `CURRENT.md` says
where it stands and what is open. `REVIEWS.md` has one row per outside review, 56 to 58, and a
table saying where the statement answers each finding of the last. `VERIFICATION.md` says what
each declaration and check verifies. `intake/` is the input as received: the statement draft,
the briefs and replies verbatim, and exploratory code under no gate. The report is
`prompts/2026-12-05-design-theorem/REPORT.md`.

The accounts of 3 and 4 December, `../2026-12-03-in-fact-calibration/` and
`../2026-12-04-cap-on-listed-event/`, are the priced account and the cap this statement stands
on. All names are provisional.

## Run

    python3 run.py          # exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; fixed seeds where it samples; a few
seconds. `tests/run.py` hands over to `run.py` so the repository-level runner finds it. The
Lean: `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.DesignTheorem` from
`lean/`; in CI, the `lean` job.
