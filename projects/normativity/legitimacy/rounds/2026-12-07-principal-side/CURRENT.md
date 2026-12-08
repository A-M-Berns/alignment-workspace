# Her judgment under the reference plan: where it stands (2026-12-07, after the first follow-up)

Paths are relative to this directory. Nothing here is registered; no Lean file belongs to the
round.

**Verdict of the round.** REFERENCE-DEFICIENCY-AT-MOST-H-OVER-4G-UNDER-A-RANDOMISED-REPORT-ON-PAPER-WITH-MEMBERSHIP-A-TARGET — for a principal who is a market, on paper and at sequence level: if her market is not exploited by the comparison traders of a declared class of rules (computed from her record, her earlier prices and continuous functions of the day's prices, in time polynomial in the reading day), then for every covered decision problem and every rule of the class the long-run advantage of the rule over the decision taken on her randomised grid report is at most H/(4G), for the mixture and, almost surely, for the realised acts when the rounding coin is independent of the answer; from her exact price a continuous response gives an error equal to its smoothing; a deterministic report carries a margin term that cannot be dropped where the answer may depend on her price. The bound joins the merged preservation result with the reference deficiency replaced by H/(4G) when the record tells her stage which episodes are reference starts (FIT.md). The step from non-exploitation to the average used rests on kernel-checked lemmas (TwoInductor.Quest.Hyp.stake_sum_le, WeightedBet.SubLin.of_eps, WeightedBet.SubLin.avg) not assembled as one declaration. Not shown: membership of the comparison traders in the class her market's existence theorem covers. Living notes: REFVALUE.md, FIT.md. Open: membership as a compiler, her own lights, the margin term for questions whose answer cannot depend on her price, the assembled chain in Lean, the disclosure rule for the join (item 204).

## Standing of each part

| part | standing |
|---|---|
| Lemma 1, the pointwise inequality, and its degenerate cases (§2) | on paper; tested on finite grids by `run.py` |
| Lemma 2 and Theorem R, randomised report, mixture (§3) | on paper; pointwise bound tested by `run.py` |
| Theorem R′, realised acts under (RC) (§3) | on paper; the instance without (RC) recomputed by `run.py` |
| Proposition C and the quadratic response (§4) | on paper; projection formula, optimality, `θ/2` and the Lipschitz bound tested by `run.py` |
| Repair A and the tapered stake's cost (§5) | on paper; instance recomputed by `run.py` |
| Proposition N, the margin term not droppable, and admissibility of its world (§5) | on paper; numbers recomputed by `run.py` |
| non-exploitation to `limsup ⟨c(y−r)⟩ ≤ 0` | kernel-checked pieces (`stake_sum_le`, `SubLin.of_eps`, `SubLin.avg`); not one declaration |
| the comparator class under ruling 4 (§6) | on paper; instance recomputed by `run.py` |
| Corollary Q, Proposition 6, Proposition 7 (§§7–9) | on paper |
| Proposition 8 with projection, and the randomised form by Kuhn weights (§10) | on paper; tested by `run.py` |
| instances (i) to (iii) (§11) | exact, recomputed by `run.py` |
| Target M, membership as a compiler (§12) | target |
| by her own lights (§13) | target; the illustration recomputed by `run.py` |
| the strongest true sentence (§14) | on paper, conditional on Target M and, for the R-starts, on `FIT.md` §2 |
| `FIT.md` §1, the randomised report inside the merged result | on paper |
| `FIT.md` §2, the benchmark and recognisability of a reference start | on paper; the timing read from `../2026-12-07-composition/COMPOSITION.md` §1 |
| `FIT.md` §3, the join | on paper, conditional on disclosure, Target M and the merged Target TP |
| inputs and standards tables (§16) | living note |

**Reopening conditions.** None: nothing is closed.
