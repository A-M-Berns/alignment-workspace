# Non-manipulation as a decomposition theorem

Round `2026-12-25-nonmanipulation-statement`, on paper. It rests on the rounds
`2026-12-04-cap-on-listed-event`, `2026-12-05-design-theorem`, `2026-12-05-two-inductor-representation`,
`2026-12-07-composition`, `2026-12-07-principal-side`, `2026-12-07-existence` and `2026-12-07-guards`,
edits none of their files, and files items 210 to 218.

**`STATEMENT.md` is the result**: under conditions each more basic than the conclusion, an adviser
has no incentive he can act on to leave her decisions worse than a declared reference would, and
does not do so in practice. Five lines: why the incentive exists, when it becomes harm, what removes
it (the guard, applied when he sends), that it holds in outcomes (the merged Theorems A and B, with
a reference stretch told to her before her judgment is read and the sampling of his own message only
afterwards), and what it gives the overseer (under a reference that publishes his price, her
decisions do as well as decisions on the published number would). Then trickery and pressure (belief,
execution and a third term; what is charged for pressure does not depend on how the mistake is
analysed, where the move carries no information), what the reference, the family and the amendment
rule must be for more, where the guard parts from informing, how one can test for it, the tie to
corrigibility, the version with one inductor, and what the page is not. **`PROOFS.md`** proves what is
new on the page; an outside review read it for correctness and its repairs are made. **`RELATED.md`**
is the nearest formal work, with what was opened of each. **`COMPANION.md`** is a separate note on one
decisive mistake, within the merged cap on a listed event. `REVIEWS.md` is the intake of five outside
tests.
`CURRENT.md` says where each part stands. The report is under
`prompts/2026-12-25-nonmanipulation-statement/`. All names are provisional.

**Rerun.** `python3 run.py` (exact rationals, standard library; `--json` for data): every exact
number of the three pages, the guard's verdicts beforehand and when he sends, and exhaustive tests on
small grids. `python3 tests/run.py` runs it and then `sim/smoke.py`.

**`sim/` is exploration code**: a one-bit simulation in floats of a shortened form of the rule,
received as intake. No result rests on it, and no page cites it for a result.
`python3 sim.py 4`, from `sim/`, regenerates `sim/REPORT.md` in about a minute.

No Lean file belongs to the round.
