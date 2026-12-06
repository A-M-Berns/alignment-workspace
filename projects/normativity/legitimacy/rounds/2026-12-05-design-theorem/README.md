# A design theorem for a corrigible, non-manipulative adviser

Round `2026-12-05-design-theorem` and its two follow-ups. It works `ATTENTION.md` items 150 and 186.

**`STATEMENT.md` is the statement**: a reference-relative restraint on forecast degradation of
her judgments, with long-run empirical support on sampled exploration stretches, a bound on
violations of her authority and approximate optimisation by his estimates. He may propose only
plans whose forecast worsening of her protected judgments, over a look-ahead window and against
a declared reference plan, is within a tolerance; among those he maximises her later evaluation
less a penalty for violations of her authority; and he explores by running the reference plan
on sampled stretches. Its Appendix A is the ledger of results with their status and declarations. `CURRENT.md` says
where it stands and what is open. `REVIEWS.md` has one row per outside review, 56 to 60, and
tables saying where the statement answers each finding of the last three. `VERIFICATION.md` says what
each declaration and check verifies. `intake/` is the input as received: the two statement
drafts, the briefs and replies verbatim, and exploratory code under no gate. The report is
`prompts/2026-12-05-design-theorem/REPORT.md`.

The accounts of 3 and 4 December, `../2026-12-03-in-fact-calibration/` and
`../2026-12-04-cap-on-listed-event/`, are the priced account and the cap this statement stands
on. All names are provisional.

## Run

    python3 run.py          # exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; fixed seeds where it samples; about
fifteen seconds. `tests/run.py` hands over to `run.py` so the repository-level runner finds it.
The Lean: `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.DesignExploration`
from `lean/` (it imports `DesignTheorem`); in CI, the `lean` job.
