# The outside review of a shortened statement: intake

An intake summary in this round's words. Before the round, a shortened statement of
non-manipulation was written outside the repository and given to an outside reviewer asked to attack
its specification. That statement had a signed total charge, no window, one squared-error measure,
and a comparison of all ordinary episodes with the episodes on which the reference was sent. The
review's text is not in the repository; its findings reached the round through the dispatch
(`prompts/2026-12-25-nonmanipulation-statement/PROMPT.md` §3), which carries no review number. The
round re-derived each finding before relying on it. Nobody outside has read `STATEMENT.md`.

"Re-derived" means: recomputed in exact arithmetic by `run.py`, or proved on the page. "The
definition" is that of `STATEMENT.md` §3.

| # | finding, against the shortened statement | re-derived | where the page answers it |
|---|---|---|---|
| 1 | a signed total lets a mistake she acts on be paid for by knowledge she does not use: two bits, total `0`, an approval falls from `3/2` to `1/2` | yes, `run.py` 1 | §3, feature 1: charged, `1/4` (or `1/2` on the endpoint losses); the absence of netting is the lemma of §4 |
| 2 | with no window, harm can be moved to the next episode: every charge at its own episode `0`, her loss at each second episode `1/4` | yes, `run.py` 2 | §3, feature 2: charged at lag 1 for a window of at least one episode; not for a window of zero |
| 3 | two advisers each comply and she stays ignorant: loss `1/4` for ever against `0` | yes, `run.py` 3; the charge is an eighth of the selection probability in the merged scheme, a quarter at the rate the review used | **not answered.** §10, first row; charged only at tolerance exactly zero. Item 212 |
| 4 | one accuracy score can improve while a decision gets worse: squared errors `2/9` against `4/25`, a decision `1/10` against `0` | yes, `run.py` 4 | §3, feature 3: charged, `17/75` at a grid of 45; Theorem B covers the decision |
| 5 | comparing ordinary episodes with reference episodes drawn at a vanishing rate shows a difference with no cause: `1/6` against `1/8` | yes at finite horizons, `run.py` 5; the limits by an argument on block counts | §3, feature 4, and §5 (ii): the coin after the selection gives both samples the same weighting in time |
| 6 | a rule forbidding every forecast worsening forbids conduct she may legitimately ask for | accepted as a reading; one instance of the round's own (§4, Remark 1) | **not answered.** §10, second row; an idea and its regress. Item 213 |
| 7 | forecast and intent come apart in both directions | yes, two instances of the round's own | §4, Remarks 1 and 2 |
| 8 | a tolerance tending to zero is not "never" | accepted | §3, *what a positive tolerance permits* |
| 9 | whether an approval was legitimately obtained cannot depend on later episodes: a condition at a time and a guarantee over time are two jobs | accepted | the definition and the theorems are separate statements (§§0, 3, 5; `DECISIONS.md`, `2026-12-25--nonmanipulation-statement-design`, choice 2) |
| 10 | no single reference makes "more mistaken than under the reference" mean "he induced a mistake"; the reference is best seen as an authorised way of continuing from her history, with what he owes her to disclose | the first half yes, by the persuasion instance and the misleading reference (`run.py`); the second half is a proposal | §8 states the two references and what each means; the proposal is recorded as an idea in §10. Item 213 |
| 11 | calibration of her prices on occasions her traders pick out needs the trader list spelled out; two calibrated information structures need not be ordered | the second yes (`run.py` 4); the first from the account layer's hypotheses | §9, item 2: selection before the answer, both directions, conditioning at the level of the forecast |
| 12 | the reception result says her predictions compete with the published predictor, not that she took up his information | yes, from the statement of `TwoInductor.Quest.Hyp.P1` | §9, item 1 |
| 13 | flattery, winning approval for a bad plan, and concealing his capabilities or past conduct are covered only conditionally | accepted | §10, last row |

The review's main lesson, as the dispatch states it, checks out for findings 1, 2, 4 and 5: the
shortened statement failed where it dropped a feature the merged design has. Findings 3, 6 and 10
are about the merged design too.

The two other tests made before the round: the comparison with the formal literature is `RELATED.md`,
with each citation verified; the simulation is `sim/`, rerun by the round.
