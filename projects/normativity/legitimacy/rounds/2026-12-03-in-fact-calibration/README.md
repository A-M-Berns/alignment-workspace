# Non-manipulation in fact: calibration on the chosen act, and the bounds on her realised loss

Round `2026-12-03-in-fact-calibration`. It answers `ATTENTION.md` items 172, 175 and 179.

**`STATEMENT.md` is the working account of non-manipulation**: he degrades her judgment with an
act iff he forecasts an estimate term — her error on a fact, on the worth of an option, or on
an appraisal — or her acting against her own rating, worse than under the reference act, the
act a declared reference policy names at that decision. Her shortfall from the best available
and her lost opportunity are two further listed quantities, reported apart. A score charges
each forecast rise on the declared charged family and credits no fall; and, with his prices
calibrated on quantities that resolve whatever he does, her realised net change in loss in any
recurring admissible class of decisions is at most his realised pay there over the rate. The
same bound holds for a contrast measured between two arms, with no state of hers before his
act. Each result carries its status where it stands, and the statement ends with a provisional
report of a test on cases. `CURRENT.md` says where the line stands.
`REVIEWS.md` has one row per outside review — 38, 39, 40, 44, 45, 46 and 47 — one for the audit
of the Lean against the statement, and a table saying where the statement answers each finding
of the last two. `VERIFICATION.md` says what
each check verifies. `intake/` is the day's input as received: the briefs and replies verbatim,
the audit, and exploratory code under no gate. The report is
`prompts/2026-12-03-in-fact-calibration/REPORT.md`.

The account of 2 December, `../2026-12-02-degrading-her-estimates/`, is the base: its score and
its two theorems are restated here unchanged, and its `HISTORY.md` holds the statements that do
not hold. All names are provisional.

## Run

    python3 run.py          # sections A to I; exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; a fixed seed where it samples.
`tests/run.py` hands over to `run.py` so the repository-level runner finds it. The Lean:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ReferenceMeasurement` from
`lean/`, which builds `CalibratedDegradation` with it, and the same for
`Workspace.Deference.Contrib.ChoiceSplit`; in CI, the `lean` job.
