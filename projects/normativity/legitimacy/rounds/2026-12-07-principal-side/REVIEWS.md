# Reviews of the principal's-side bound

Outside review 71 read `REFVALUE.md` as at commit `b2c19d95`. This page is an intake summary in the
round's words; the review's text is not in the repository, and its findings reached the round as
content in `prompts/2026-12-07-principal-side/PROMPT-followup.md` §2, which says every numerical
instance of the reviewed text was encoded and reproduces. The follow-up's executor re-derived each
correction below before adopting it and recomputes every number in `run.py`. Nobody outside has read
`REFVALUE.md` as restructured, or `FIT.md`. Provenance `ci-only`.

## Outside review 71

**Verdict as received.** The binary argument stands: the pointwise inequality, the comparison stake
and the step from non-exploitation to the average. The open question on the margin has a negative
answer. A deterministic report on a grid is the wrong main form. The maintainer's rulings that
followed are `DECISIONS.md`, `2026-12-07--principal-side-followup-rulings`.

| # | finding | status | where fixed |
|---|---|---|---|
| 1 | the deterministic report is the wrong main form; the randomised report has no margin term and keeps grid reports | adopted (ruling 1) | `REFVALUE.md` §3, Theorem R |
| 2 | the randomised report's realised form was not written out | proved | §3, Theorem R′, with the instance in which (RC) fails |
| 3 | one who can use her exact price should get a continuous response with only a smoothing error | proved, with an explicit response | §4, Proposition C and the quadratic response |
| 4 | the margin term cannot be dropped where the answer may depend on her price (`y_k = 1[r_k < 11/20]`, `G = 10`: `99/400` against `1/20`, `φ_m = 1`) | proved; the world checked admissible | §5, Proposition N |
| 5 | a tapered stake costs `(D_0 + D_1)φ_m`, not `Hφ_m` (eleven acts, a gap of `1` against `1/10 + 1/5`) | corrected | §5 |
| 6 | "everything she had at the time" is too broad: a rule testing the current price knows a price-dependent answer | adopted (ruling 4) | §6 |
| 7 | the bound is for each fixed rule, not uniform over the class | stated | §6 |
| 8 | the cases `D_0 + D_1 = 0` and `h = 0` were not treated | treated | §2 |
| 9 | one sign and a sequence of stake fractions tending to zero suffice; both signs only for ties | stated in (N) | §§1, 2 |
| 10 | the tie proposition's cutoff must vanish at every boundary of every relevant cell, with the sample gate in the stake | corrected | §9 |
| 11 | instance (iii) fails with an even number of settlement accounts | restated with `ℓ = 0`, one account | §11 (iii) |
| 12 | "every statement is category II" was false of the pointwise and sequence-level steps | replaced | Standing |
| 13 | several answers: incoherent atom prices (`r = (1, 1)`) defeat a rounding term without projection | projection with the incoherence error and its traders; a randomised form given | §10 |
| 14 | membership is better stated as a uniform compiler | stated as Target M, with what Proposition 4 covers | §12 |
| 15 | "by her own lights" needs its lemma stated; no expected net update is not enough | stated, with the `1/4`, `3/4` illustration | §13 |
| 16 | inputs: bounded settlement is a restriction of domain; the sample must be recognisable through an efficient interface; the coin's independence is a condition on the environment; small margins are not improvable for an inductor; the fifth standard is "defensible and not redundant" | adopted | §16 |
