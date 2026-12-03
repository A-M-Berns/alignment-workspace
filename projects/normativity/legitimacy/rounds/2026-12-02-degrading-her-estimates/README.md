# Non-manipulation as not degrading her estimates

Round `2026-12-02-degrading-her-estimates`.

**`STATEMENT.md` is the account of non-manipulation by his estimates**: he makes none of her
estimates, nor her choice, worse than it would have been without him, with a score that charges
each worsening and credits no improvement. The working account, with the governing definition
of the quantities and the bounds on her realised loss, is
`../2026-12-03-in-fact-calibration/STATEMENT.md`. `CURRENT.md` says where the line stands. `HISTORY.md`
gives the six statements tried on the day that do not hold, each with its smallest
counterexamples. `REVIEWS.md` has one row per outside review, 24 to 37. `VERIFICATION.md` says
what each check verifies. `intake/` is the day's input as received: the statement as put to
the last review, the briefs and replies verbatim, and exploratory code under no gate. The
report is `prompts/2026-12-02-degrading-her-estimates/REPORT.md`.

The target the account is a surrogate for is Robert Noggle's definition (*Manipulation: Its
Nature, Mechanisms, and Moral Status*, OUP 2025). All names are provisional.

## Run

    python3 run.py          # sections A to D; exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; a fixed seed where it samples.
`tests/run.py` hands over to `run.py` so the repository-level runner finds it. The Lean:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.EstimateDegradation` from
`lean/`; in CI, the `lean` job.
