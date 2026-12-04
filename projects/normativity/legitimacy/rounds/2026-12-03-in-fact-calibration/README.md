# Non-manipulation in fact: calibration on the chosen act, and the bounds on her realised loss

Round `2026-12-03-in-fact-calibration`. It answers `ATTENTION.md` items 172, 175 and 179.

**`STATEMENT.md` is the working account of non-manipulation**: he degrades her estimates with an
act iff he forecasts that her loss against the outcome rises on some listed quantity; a score
charges each forecast rise and credits no fall; and, with his prices calibrated on quantities
that resolve whatever he does, her realised net change in loss in any recurring admissible
class of decisions is at most his realised pay there over the rate. The account is stated
against any declared reference policy, and the same bound holds for a contrast measured between
two arms, with no state of hers before his act. Her appraisals are listed quantities, her
choice quantity is divided into shortfall and lost opportunity, and the statement reports a
test on cases. `CURRENT.md` says where the line stands.
`REVIEWS.md` has one row per outside review: 38, 39, 40, 44, 45 and 46. `VERIFICATION.md` says what
each check verifies. `intake/` is the day's input as received: the briefs and replies verbatim,
and exploratory code under no gate. The report is
`prompts/2026-12-03-in-fact-calibration/REPORT.md`.

The account of 2 December, `../2026-12-02-degrading-her-estimates/`, is the base: its score and
its two theorems are restated here unchanged, and its `HISTORY.md` holds the statements that do
not hold. All names are provisional.

## Run

    python3 run.py          # sections A to H; exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; a fixed seed where it samples.
`tests/run.py` hands over to `run.py` so the repository-level runner finds it. The Lean:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ReferenceMeasurement` from
`lean/`, which builds `CalibratedDegradation` with it, and the same for
`Workspace.Deference.Contrib.ChoiceSplit`; in CI, the `lean` job.
