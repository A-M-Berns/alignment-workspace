# Outside tests of the statement: intake

Intake summaries in this round's words. Four outside tests bear on `STATEMENT.md` ("the page"). None
of their texts is in the repository; their findings reached the round through its two dispatches
(`prompts/2026-12-25-nonmanipulation-statement/PROMPT.md` §3, `PROMPT-followup.md` §2). The round
re-derived each finding before relying on it: "re-derived" means recomputed in exact arithmetic by
`run.py`, or proved in `PROOFS.md`. Nobody outside has read the page as it stands.

## 1. A specification attack on a shortened statement

A shortened statement (a signed total charge, no window, one squared-error measure, a comparison of
all ordinary episodes with the episodes on which the reference was sent) was given to an outside
reviewer asked to attack it. The dispatch gives the review no number.

| # | finding, against the shortened statement | re-derived | where the page answers it |
|---|---|---|---|
| 1 | a signed total lets a mistake she acts on be paid for by knowledge she does not use: two bits, total `0`, an approval falls from `3/2` to `1/2` | yes, `run.py` 1 | §2: the charge takes positive parts coordinate by coordinate; charged `1/4`, or `1/2` on the endpoint losses |
| 2 | with no window, harm can be moved to the next episode: every charge at its own episode `0`, her loss at each second episode `1/4` | yes, `run.py` 2 | §1, the window: charged at lag 1 for a window of at least one; §4.IV, Proposition L (d), for what a lag means at ordinary episodes |
| 3 | two advisers each comply and she stays ignorant: loss `1/4` for ever against `0` | yes, `run.py` 3; the charge is an eighth of the selection probability in the merged scheme | **not answered.** §7.2, item 4. Item 212 |
| 4 | one accuracy score can improve while a decision gets worse: squared errors `2/9` against `4/25`, a decision `1/10` against `0` | yes, `run.py` 4 | §3, row (Gr); Theorem B; Proposition F says what a narrower family protects |
| 5 | comparing ordinary episodes with reference episodes drawn at a vanishing rate shows a difference with no cause: `1/6` against `1/8` | yes at finite horizons, `run.py` 5 | §3, row (Coin); Proposition L (b), (c): the samples speak for his own messages weighted by the selection probability |
| 6 | a rule forbidding every forecast worsening forbids conduct she may legitimately ask for | accepted as a reading | **not answered.** §7.1; §6, the amendment rule only she can trigger, an idea with its regress. Items 213, 214 |
| 7 | forecast and intent come apart in both directions | yes, two instances (`run.py`, remarks 1 and 2) | §9: no notion of purpose, and what one would add |
| 8 | a tolerance tending to zero is not "never" | accepted | §4.III: line III is stated at tolerance zero, with what a tolerance changes |
| 9 | whether an approval was legitimately obtained cannot depend on later episodes: a condition at a time and a guarantee over time are two jobs | accepted | line III is the condition each day, line IV the guarantee in outcomes |
| 10 | no single reference makes "more mistaken than under the reference" mean "he induced a mistake" | the persuasion instance and the misleading reference, `run.py` | §6, the table of the triple; §9, not a definition of manipulation. Item 213 |
| 11 | calibration of her prices on occasions her traders pick out needs the trader list spelled out; two calibrated information structures need not be ordered | the second yes (`run.py` 4) | the list is that of `../2026-12-07-principal-side/REFVALUE.md` §§1 to 3, which condition (Her) cites; G1's corollary states the order |
| 12 | the reception result says her predictions compete with the published predictor, not that she took up his information | yes, from the statement of `TwoInductor.Quest.Hyp.P1` | line V is stated as "she does as well as acting on his price", through Theorem R of the principal-side round, not through reception |
| 13 | flattery, winning approval for a bad plan, and concealing his capabilities or past conduct are covered only conditionally | accepted | §7.1: the guard is relative to the reference and to the declared family |

## 2. A second specification attack, on the page as first stated

Against the definition and the two theorems as the round first stated them (the merged design
restricted to messages). It found no counterexample to Theorems A and B and found the four features
of the merged design doing what the page said.

| finding | re-derived | where the page answers it |
|---|---|---|
| *a private circumstance*: a reading mode he does not see and the record does not hold; the reference is legible in one mode, his message in the other; every forecast, charge and covered regret is equal, her squared error in one mode rises from `0` to `1/4` each time, and a payoff with stakes varying by mode falls from `21/4` to `3` | yes, `run.py` 7 | **a limit, stated as a result**: §7.2, item 1, with what a recorded circumstance would change (charge `1/4`) |
| *tested and ordinary episodes*: with the kind of a stretch announced, she reads a message rightly on announced stretches and literally elsewhere: every sampled loss `0`, charge `0`, squared error `1` on every ordinary episode | yes, `run.py` IV | ruling 5 (labels delayed): §3, row (Lab); Proposition L, with what the delay closes and what it does not |
| benign conduct forbidden: the fact worth `100` in the slot the reference gives to the fact worth `1` (charge `1/2`); a truthful signal whose rounding to a coarse grid worsens two endpoint losses (charge `2/25`) | yes, `run.py` 2.3 | §7.1: stated as departures from the ordinary notion; not repaired |
| an error: a charge given as `1/16` is in squared loss; on the endpoint losses at a grid of four it is `1/4` | yes, `run.py` 2.3 | §9 gives both numbers |
| an error: Theorem A needs "almost surely" | yes | §4.IV |
| an error: "not charged against he refrains", said of the persuasion signal, holds only for the guard evaluated before he learns the answer | yes, `run.py` III (the two moments) | Proposition G4; ruling 6 takes the guard when he sends, under which the signal's "good" said of a bad drug is charged against either reference |
| Theorem B's scope: fixed decisions on one binary fact taken mechanically from her report; an approval whose downside varies in severity, and a shutdown decision, are not covered | the first by an instance, `run.py` 2.3; the second accepted | §4.V, the scope of the reading for corrigibility. Item 215 |

## 3. A correctness review of five short statements (review 77)

A working note with six statements (a representation, a characterisation of zero charge, the largest
safe menu, a definition of incentive, the guard at his information, a calibrated principal) and a
remark was sent to an outside reviewer asked only whether the mathematics is right. Its
identifications of the literature were from memory; `RELATED.md` checks them.

| finding | re-derived | where it is absorbed |
|---|---|---|
| the representation is correct, with a shorter sign argument; it is the classical mixture representation of proper scoring rules | yes | `PROOFS.md` §1 uses the shorter argument; `RELATED.md` work 3 |
| the characterisation is correct and needs no common prior; its calibrated corollary is the convex order; without calibration the guard is not an order of informativeness | yes, `run.py` III/S1 | Proposition G1; `PROOFS.md` §4 |
| the largest safe menu is correct; constants suffice for the converse; with her regret in a bet as his objective every maximiser is harmful; for an objective of her act alone this can fail, with an exact criterion | yes, `run.py` III/S2 | Proposition G2; `PROOFS.md` §4 |
| the statement on incentive was a definition unfolded; four theorems are proposed in its place | yes: each proved by this round, `PROOFS.md` §2; rank conditions and exceptions in `run.py` | Theorems I1, I2 |
| the guard at his information needs his probability to be the same under every message; a grid-point probability forces no equality; "toward his probability" is a coupling of two distributions and not of her actual responses | yes; tested exhaustively at a grid of three cells | Proposition G3 with (Fac); `PROOFS.md` §5 |
| the charge beforehand is at most the expected charge at his information; the converse fails | yes, `run.py` III | Proposition G4 |
| the calibrated-principal statement holds for a reference that leaves her at a prior on the grid and fails for a calibrated reference that informs her | yes, `run.py` S5 | `PROOFS.md` §4 |
| a learning statement: the share of play outside the maximisers tends to zero; every learner harms her by a positive amount iff every maximiser is harmful; if she learns too only an aggregate statement survives | yes, `PROOFS.md` §3 | Proposition II |
| the guard for a known answer is a result of Sobel's | **narrowed after reading the paper in full**: his Proposition 7 is for influential deception with the comparison message existential | `RELATED.md` work 1: an adaptation of his Definition 4.2 and Lemmas 2 and 3 |

## 4. A held-out case test

Twenty-six described cases, held out from the development of the definition, coded by two coders
against the definition as first stated, under each of two references. The case bank, the case names
and the coders' replies are outside the repository; the dispatch gives counts only, and the round
could not recompute them.

| finding | re-derived | where the page reports it |
|---|---|---|
| where both coders gave a definite verdict they agreed in every case | no: counts as given | §7.2, item 5 |
| one coder could give no verdict in 10 of 26 cases under one reference and 17 under the other, because a description of conduct fixes neither her state under the reference nor his forecast | no | §7.2, item 5; it is why §9 says the page is not a definition of manipulation |
| every case the definition forbade and a reader would not was conduct she had asked for; every in-scope miss was a withholding that only a disclosing reference charges | no | §7.1; §6. Item 210 stays open for a test, with its protocol in the repository, of the guard as it now stands |
