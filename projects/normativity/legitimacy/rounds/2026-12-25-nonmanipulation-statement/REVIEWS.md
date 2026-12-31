# Outside tests of the statement: intake

Intake summaries in this round's words. Six outside tests bear on `STATEMENT.md` ("the page"). None
of their texts is in the repository; their findings reached the round through its dispatches
(`prompts/2026-12-25-nonmanipulation-statement/PROMPT.md` §3, `PROMPT-followup.md` §2,
`PROMPT-followup-2.md` §2, `PROMPT-followup-4.md` §2). The round re-derived each finding before
relying on it: "re-derived" means recomputed in exact arithmetic by `run.py`, or proved in
`PROOFS.md`. **In §§1 to 5, where a finding is answered is given by section of the text each test
read; the statements those sections held are found by name in the page, in `PROOFS.md` or in
`FRONTIER.md`.** §6 gives the present sections. No outside test has read the page, `PROOFS.md` or
`FRONTIER.md` as they stand; the page marks, statement by statement, which review read which proof
and what has changed since.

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
| 5 | comparing ordinary episodes with reference episodes drawn at a vanishing rate shows a difference with no cause: `1/6` against `1/8` | yes at finite horizons, `run.py` 5 | §3, row (Coin); Proposition L (b), (c): the samples speak for the occasions on which he chose a message of his own, weighted by the selection probability |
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
| *tested and ordinary episodes*: with the kind of a stretch announced, she reads a message rightly on announced stretches and literally elsewhere: every sampled loss `0`, charge `0`, squared error `1` on every ordinary episode | yes, `run.py` IV | the label rule (the sampling of his own message is told to her only after her judgment is read): §3, row (Lab); Proposition L, with what the rule closes and what it does not |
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

## 5. A correctness review of the proofs (review 78)

`PROOFS.md` and §§1 to 6 of the page, as they stood at commit `7eb12b97`, were sent to an outside
reviewer asked only whether the mathematics is right. As the dispatch reports it: nothing at the core
is false, and Theorem V's assembly is correct. Each repair below was re-derived before it was made.
The dispatch also gave four choices as adopted (`DECISIONS.md`,
`2026-12-29--decomposition-theorem-corrections-design`); they are not findings of the review.

| finding | re-derived | where it is answered |
|---|---|---|
| Theorem I1's pointwise form holds on the whole fixed-prior domain with the prior strictly inside the unit interval, and is not claimed elsewhere | yes: the proof uses that both answers carry mass and that the two conditional distributions range freely | §4.I; `PROOFS.md` §2 |
| Theorem I2's calibrated claim also holds at a fixed interior prior for a grid of three cells or more; "Hence" needs the independence hypothesis, which fails on the calibrated laws at one cell (every covered regret is zero) and at two | yes, `run.py` c2 I2, c2 'Hence' | §4.I; `PROOFS.md` §2 |
| Proposition II: when every message maximises his objective no gap is defined; clause (c) is for tolerance zero | yes, `run.py` c2 II | §4.II; `PROOFS.md` §3 |
| "charge 2" for a report equal to one minus the answer, against a report equal to the answer, is at a grid of two cells with unit weights; every stated charge should name its grid and weights | yes: the charge is the number of cells, `run.py` c2 G1 | the convention in the page's first paragraph; each instance names its grid |
| Proposition G4 is about conditional expectations; nothing assumed of his market gives its forecasts the tower identity | yes | G4 is asserted of his market under (Coh)(ii) only: §§2, 4.III |
| Proposition L: invariance of the answer to the coin at selected episodes does not give the common value; with the answer equal to the indicator of selection and a constant report, the loss is one at A-starts and zero at unselected episodes | yes, `run.py` c2 L (i) | condition (Inv+), invariance to the selection and the coin at every eligible choice; (Inv) kept where both samples are selected: §3; `PROOFS.md` §6 |
| Proposition L: what is proved is an average over the episodes at which he chose a message of his own, those where the coin replaced it included, not over the episodes at which his message was sent: two thirds against four sevenths in an alternating instance | yes, `run.py` c2 L (ii); four sevenths is the average over sends weighted by the selection probability, and the unweighted one is two fifths | Proposition L (b); §0; Theorem V's extension; §7.2 |
| Proposition L: a coordinate's allowance is the tolerance over its weight; the last sentence of (d) is an aggregate comparison at lag zero over later choices | yes | Proposition L (b), (d) |
| Theorem V: the benchmark is the number actually published, the rounded price | yes | §4.V |
| Theorem V: condition (Sep) is sufficient and not the weakest | yes: a sample of hers differing from the reference starts on a vanishing fraction serves | §4.V; `PROOFS.md` §7; item 214 |
| Theorem V: the pooled instance is flawed. Its message is sent in one of his circumstances only, so its form reveals the circumstance; a trader who sees the form and stakes toward his price gains a fifth per episode; with the form visible her posteriors on reference-form episodes are 15/16, 3/8, 5/8, 1/16 | yes, `run.py` c2 V | replaced by an instance in which her report is the posterior given all she sees, the form included; both replacements the dispatch names were verified, and the one kept needs no selection probability that depends on a circumstance outside the record: §4.V; `PROOFS.md` §7 |
| what the instance refutes: getting the second step from non-exploitation on a pooled sample; not Theorem V with an independent hypothesis on the reference starts | yes | §4.V; `PROOFS.md` §7 |
| Proposition Am: non-exploitation by the class-conditioned test traders is a hypothesis (two classes with opposite losses and forecasts of one half have no pooled error); the proposition does not give Theorem V configuration by configuration | yes, `run.py` c2 Am | Proposition Am; `PROOFS.md` §8 |
| Proposition F: the one-prior form needs the prior strictly inside the unit interval | yes, `run.py` c2 F, with the boundary case | §6; `PROOFS.md` §10 |
| his market's forecasts on a day need not be the expectations of any joint law of report and answer: forecasts of one for two disjoint endpoint events | yes, `run.py` c2 (Coh) | assumption (Coh), with which statements need it, what non-exploitation gives of it, and a target for it in the limit: §2; `PROOFS.md` §12; item 218 |
| the table of the triple: "when he sends" needs the factorisation hypothesis; "every line" for the amendment rule overstates Proposition Am; a silent reference can, and need not, hold line V's benchmark to the value of the prior; a sentence of the calibrated corollary equates two conditions that differ at one point, where the two losses tie | yes, `run.py` c2 table, c2 corollary | §6; `PROOFS.md` §4 |
| Proposition D: the third term's expectation vanishes under a conditional calibration of her report, and not merely when her departures carry no information; guarding belief, execution and the total does not control the third term separately | yes, `run.py` c2 D, two instances | §5; `PROOFS.md` §9 |
| `COMPANION.md` used the vocabulary of trials for his sending a message | yes | `COMPANION.md` §§2, 4 |

Section 5 of the page was rewritten in the same pass from a first-hand reading of the book on the
mistake account by the dispatching session; that reading is not an outside review, and `RELATED.md` §5
records what was taken from it and on what the section numbers rest.

## 6. A correctness review of the page on expected-value securities (the third correctness review)

The page and its proofs as they stood at commit `6288a1c7` were read by an outside reviewer for
correctness. The dispatch (`PROMPT-followup-4.md` §2) gives the review no number, states its repairs
and nothing else of it, and does not say which files it was given beyond those its findings name
(`STATEMENT.md` and `PROOFS.md` as they then stood). Each repair was re-derived before it was made.
"Where answered" is by section of the files as they stand.

| finding | re-derived | where answered |
|---|---|---|
| the instance at a vanishing rate was false as written: with blocks of length `4·81^n` the security `1/4` is not right on the takes (both averages near `1/28` at the end of a first quarter); with blocks of length `4·9^n` the hypotheses hold, her payoff tends to `1/2`, and the plain average of the fixed act's reward has limit inferior `1/4` and limit superior `3/4` | yes, `run.py` c4 (three checks) | `FRONTIER.md` §1 |
| the hypothesis (N2) is not the weakest: given (N1), right on average over the takes that were her recommendation, normalised by the size of the class, is enough; that form does not give the rate-weighted part of the lemma | yes: the proof is rewritten from that form, and the two forms are compared | `PROOFS.md` §7; `FRONTIER.md` §1; the page, §6 |
| the lemma needs a rate strictly between `0` and `1`, stated; at rate `0` every observed security can be right while a fixed act earns `1` against her `1/2` | the instance yes, `run.py` c4; the proof uses only that the rate is positive, and at rate `1` its bound is trivial | `PROOFS.md` §7 |
| the corollary on her payoff: an incentive exactly where the gain to her expected opportunity exceeds the loss in her expected regret and that loss is positive; raising both together is not enough | yes, `run.py` c4, with the pair `(0,0,0)`, `(1,1,0)` | the page, §4 (I); `PROOFS.md` §2 |
| Theorem B in payoffs: the combined allowance is a statement with one limit superior over the shared budget; two separately computed allowances do not add to it | yes, `run.py` c4 | the page, §4 (IV); `PROOFS.md` §5 |
| comparative strengths: the first claim of (ii) is not licensed (the family of her classes is not closed under intersection); the second half of (iv) is false as stated (two rows and two published values: `3/4` against `1/2`); (i) needs the tests, her draw and a positive constant rate, and carries the allowance | yes; the instance in `run.py` c4 | `FRONTIER.md` §2; (i) on the page, §6, and in `PROOFS.md` §7 |
| trickery and pressure: "her action values are out of line exactly where" needs the act's payoff to depend on the answer; "out of line, so that her act differs" is not an implication; the finiteness of a class with a gap bounded below is for classes that have the tests and the sampling | yes, `run.py` c4 | `FRONTIER.md` §1; the page defines pressure by the execution gap, with no action values (§5) |
| the condition (NI) equates the sum of the belief and execution terms across the two readings, not each (the bet priced `3/5`: `1/5 + 1/10` against `3/10 + 0`) | yes, `run.py` c4 | the page, §5, Proposition Inv; `PROOFS.md` §6 |
| a quantity through its mean: the form at his information needs the distribution of the quantity, not only its mean, to be the same under the action and the reference (`0` to `1/4`); the quantile reduction is for the lower quantile of one coherent belief only | yes, `run.py` c4 (two checks) | `FRONTIER.md` §3 |
| nothing is to be claimed in plain averages at a vanishing rate | accepted | the page, §4 (IV), Proposition L, and §7; `FRONTIER.md` §1 |
| each action's security is tested only where that action is sampled infinitely often | accepted | the page, §4 (II), Proposition II′; `PROOFS.md` §3 |
| a forecast defined as a difference of two securities need not lie in the unit interval or equal his security for the sum | yes, `run.py` c4 | `FRONTIER.md` §4; the page defines no forecast of her payoff, and says of the defined forecast of a regret taken from her belief that it is his security only under (Coh) (§4 (III)) |
| an incentive in the existential sense does not make the chosen maximiser harmful; Proposition II's condition is needed | yes, `run.py` c4 | the page, §4 (II) |
| the pooled instance's numbers are for a principal who does not explore; with exploration at rate `ε` her regrets are `(1 − ε)R_0 + εR_uniform`, and the instance stands for `ε < 1/8` | yes, `run.py` c4; the round's derivation has it stand for every rate below `1/4` (two acts: the allowance is `ε/2`, the shortfall on the reference starts `1/8`), which contains the dispatch's range | the page, §6; `PROOFS.md` §7 |
| the example of securities coherent on average and incoherent every day should use forecasts `(1/2 + 1/(k+2), 1/2)` | yes, `run.py` c4 | `FRONTIER.md` §4 |
