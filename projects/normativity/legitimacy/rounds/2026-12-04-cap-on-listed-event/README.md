# A cap on a listed irreversible event: the gate with a lifetime budget, on the executed record

Round `2026-12-04-cap-on-listed-event`. It answers `ATTENTION.md` item 180 and, for a listed
event only, part of item 173.

**`STATEMENT.md` is the statement**: a declared reference policy; her exposure to a listed
event at a record, the chance it ever happens if the reference policy runs from there; a
credible set of models; an admissible charge on each executed act, at least the largest rise in
exposure any credible model expects; and a gate that keeps the running total within a lifetime
budget. Under a class of models that contains the truth, the chance the event ever happens is
at most her exposure at the start plus the budget plus a term for the truth leaving the
credible set, and the same from every later record. Each result carries its status where it
stands. `CURRENT.md` says where it stands and what is open. `REVIEWS.md` has one row per
outside review, 41 and 49, and a table saying where the statement answers each finding of the
second. `VERIFICATION.md` says what each declaration and check verifies. `intake/` is the
day's input as received: the briefs and replies verbatim, and exploratory code under no gate.
The report is `prompts/2026-12-04-cap-on-listed-event/REPORT.md`.

The account of 3 December, `../2026-12-03-in-fact-calibration/`, is the priced account this
result stands beside; the two share the reference policy and the executed record. All names
are provisional.

## Run

    python3 run.py          # sections A to E; exit nonzero on any failed check
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; no network; fixed seeds where it samples; about
fifteen seconds. `tests/run.py` hands over to `run.py` so the repository-level runner finds it.
The Lean: `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ExposureGate` from
`lean/`; in CI, the `lean` job.
