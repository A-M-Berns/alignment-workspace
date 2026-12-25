# Non-manipulation, stated alone

Round `2026-12-25-nonmanipulation-statement`, a consolidation on paper. It rests on the rounds
`2026-12-04-cap-on-listed-event`, `2026-12-05-design-theorem`, `2026-12-05-two-inductor-representation`,
`2026-12-07-composition`, `2026-12-07-principal-side`, `2026-12-07-existence` and `2026-12-07-guards`,
edits none of their files, and files items 210 to 213.

**`STATEMENT.md` is the result**: the part of the legitimacy line that concerns manipulation, in one
place. A definition (a constraint on each message, by his forecast of her protected judgments against
a declared reference), Theorem A (her realised mistakes on sampled stretches exceed those under the
reference by no more than he forecast), Theorem B (every covered decision of hers goes at least as
well in the long run as under the reference), each with its standing; the relation to the mistake
account; what holds at a finite time; the two references; the principal as an inductor; what is not
covered; the inputs. `RELATED.md` is the nearest formal work. `REVIEWS.md` is the intake of the
outside review of a shortened statement. `CURRENT.md` says where each part stands. The report is
under `prompts/2026-12-25-nonmanipulation-statement/`. All names are provisional.

**Rerun.** `python3 run.py` (exact rationals, standard library; `--json` for data): every exact
number of `STATEMENT.md` and the definition's verdict on five constructions. `python3 tests/run.py`
runs it and then `sim/smoke.py`.

**`sim/` is exploration code**: a one-bit simulation in floats of a shortened form of the rule,
received as intake. No result rests on it; `STATEMENT.md` cites its findings as observations.
`python3 sim.py 4`, from `sim/`, regenerates `sim/REPORT.md` in about a minute.

No Lean file belongs to the round.
