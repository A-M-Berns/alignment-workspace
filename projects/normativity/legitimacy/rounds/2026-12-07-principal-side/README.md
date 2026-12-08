# Her judgment under the reference plan, worth deferring to, from her being a market

Round `2026-12-07-principal-side`. It answers `ATTENTION.md` item 204, filed by it, and rests on
the round `2026-12-05-two-inductor-representation`.

**`REFVALUE.md` is the result**: for a principal who is a market, acting on her grid report of a
yes-or-no question is not beaten in the long run, on any covered decision problem, by any rule
of a declared class run from her observation (her record, the ledger of what he published, her
earlier prices), except by a rounding term `(D_0+D_1)/(2G)` and a margin term; with a randomised
report the bound is `H/(4G)`. The hypothesis is that her market is not exploited by an explicit
comparison family, one trader per rule and decision problem; that the family is in the class
her market's existence theorem covers is a target. `CURRENT.md` says where each part stands.
The report is `prompts/2026-12-07-principal-side/REPORT.md`. All names are provisional.

## Run

    python3 run.py          # exact checks of REFVALUE.md's instances and pointwise bounds
    python3 run.py --json   # the same as data

Python 3.9+ standard library; exact rationals; a fixed seed for the random decision problems;
a few seconds. `tests/run.py` hands over to `run.py` so the repository-level runner finds it.
No Lean file belongs to the round.
