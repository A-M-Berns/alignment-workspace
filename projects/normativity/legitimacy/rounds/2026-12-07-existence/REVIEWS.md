# Reviews of the existence round

Outside review 72 read `MEMBERSHIP.md` and `LIBRARY.md` as at commit `faae321c`, without the pinned library, and judged
from their descriptions. This page is an intake summary in the round's words; the review's text is not in the repository,
and its findings reached the round as content in `prompts/2026-12-07-existence/PROMPT-followup.md` §2, which says its
numerical points were encoded and reproduce. The follow-up's executor re-derived each correction below before adopting it.
Outside review 73 read `SINCERE.md` and `MEMBERSHIP.md` §§1.2 and 5 as at commit `a0074c27`, also without the library; its
findings reached the round as content in `PROMPT-followup-2.md` §§1, 2, and the second follow-up's executor re-derived each.
Nobody outside has read the corrected texts or the Lean file. Provenance `ci-only`.

## Outside review 72

**Verdict as received.** Existence stands. Several membership verdicts needed repair as written. The three-slot instance
supports a stronger conclusion than was drawn. The gap in usefulness is one question: what may justify admitting a plan
before its own occasions can teach him anything. The maintainer's rulings that followed are `DECISIONS.md`,
`2026-12-07--sincere-publication-rulings`.

| # | finding | status | where fixed |
|---|---|---|---|
| 1 | "everything rests on hypotheses of one kind" is too broad: record accuracy, settlement, balance, sampling, reception or invariance are needed too | corrected | `MEMBERSHIP.md` §0 |
| 2 | a record holding fair coin tosses is computed by no program almost surely, not always; what is unavailable is a theorem invoked through the library's criterion class, not every familiar consequence | corrected; the library's day-reading traders named as a constant subfamily | §1.4 |
| 3 | uniqueness of the coupled run is a short induction from prefix determination and was not stated | proved, kernel-checked | §1.2 (d′); `FirmOverTraders.coupled_run_unique` |
| 4 | "computable" was not said relative to what | stated: relative to an effectively presented prefix, for a uniformly computable emitter | §1.2 (e) |
| 5 | the gate bit depends on the current event charge as well as on the ledger; the order of generation was not stated | stated | §2.0, §6.1 |
| 6 | the condition atoms of a family conditioned on a communication cannot be "recorded with" the day's prices: they are named before the forecast and their truth enters a later stage | corrected | §2.2, §6.1 |
| 7 | "not a member" for the reference plan's label odds claims more than is shown | replaced by what is shown and what is not; the surrogate's one-episode difference stated | §2.2, §3 |
| 8 | Proposition 4W's fallback emitter proves causality; agreement with the intended trader needs every historical input rebuilt from the stage of its own day | restated in two parts | §2.0 |
| 9 | two expressions of the table were abbreviated | written out, with the constant cap weight on $A^0$ and rational weights and schedules | §2.1 |
| 10 | C1 does contain the tolerance | corrected | §4, item 4 |
| 11 | the size condition is the encoded length of each rational, not $\log(1/\mu_k)$ | corrected | §2.1, §4, item 3 |
| 12 | the allowance of C3 and C5 is whole only where the charge reaches the tolerance | corrected | §4, item 6 and the paragraph after the proposition |
| 13 | Remark F holds on a fixed record; it need not preserve the coupled run and says nothing of the constructed market | scoped; the conclusion restated as no uniform finite-episode guarantee | §4 |
| 14 | the evidence-indexed schedule is a schedule and no bound on his imprecision | the reading removed | §4 |
| 15 | a positive tolerance permits a plan he forecasts to worsen her judgment by less than the tolerance | stated | §0, §4 |
| 16 | Target V-c's exploration schedule is irrational | a rational schedule of the same order given, the target's conditions on it checked | §4 |
| 17 | the instance supports $\liminf\langle S\rangle\ge\tfrac12$: the misleading slot's draw frequency tends to zero by Kronecker's lemma and the strong law | proved | §5, Proposition I2 |
| 18 | the misleading slot is drawn with probability $\tfrac4{15}$ at episode $0$ and then runs with probability $\tfrac15$ | recomputed and stated | §5 |
| 19 | "constrained by nothing" should be: calibration on realised occasions does not identify the forecasts of a plan never tried; four levels of the claim that the revealing slot need not be admitted | replaced; the four kept apart; a run exhibited for the third, its last step a reading | §5 |
| 20 | a charge tending to zero need not fall below a tolerance that shrinks faster | stated | §4, §5 |
| 21 | the line's separation of him from the world is exactly the frozen stage | stated | §6.1 |
| 22 | the input table's "how one would know" claimed more than its mechanisms give (consistency is not truth; append-only does not prevent an opposite literal; a log does not show that a report measures the judgment) | corrected | §6.1 |
| 23 | the order of formalisation | revised | §6.2 |
| 24 | the question behind the usefulness gap | taken up under the maintainer's rulings | `SINCERE.md` |

## Outside review 73

**Verdict as received.** The self-comparison construction is sound, and the bound $\tfrac1{2G}$ per question follows once the
record with his entries removed really is her record under the reference plan. Three statements needed repair as written: the
existence proof of the self-comparison accounts, the invariance hypothesis of Theorem S6, and the order of the local allowances
in its proof. Admitting a plan on the strength of Theorem S6 is a different thing from his forecasting no harm. The
dispatching session's recommendations that followed are `DECISIONS.md`, `2026-12-07--admission-and-self-comparison-adopted`.
Every numerical point below was recomputed in exact rationals by the executor (a script outside the repository).

| # | finding | status | where fixed |
|---|---|---|---|
| 1 | the opening claimed more than is proved: "no rule she could have run", "any rule that ignores the ledger", "worth something", "cannot worsen her judgment" | replaced by the statement proved, with its scope (sampled, long-run, comparative, unclocked, no forecast of no harm) | `SINCERE.md` §0 |
| 2 | S1 used hypotheses it did not name: an infinite sample, a feature representation of the stake (continuity does not give one), the number and sample membership before trading, (N) per rule, the conditional form of (RC) with adaptedness and settlement | named | §2, S1 |
| 3 | S1's squared-loss clause needs the gated reception accounts unexploited; $(r-y)^2-(q-y)^2+(q-r)^2=2(q-r)(y-r)$ | made conditional; identity checked | §2, S1 |
| 4 | S2's balance hypothesis was not stated as used | stated; it is (H2⁺) with (D′) and Proposition F's lag; a fixed probability in $(0,1)$ would do | §2, S2 |
| 5 | Instance D's scope, and its periodic assignment | scope stated (fixed-act accounts and reception only; excluded by the parity comparator; a stipulated sequence); independent fair coins, log-growth $\tfrac12\log(1-\tfrac\varepsilon2)+\tfrac12\log(1+\tfrac\varepsilon2)<0$, losses $0$ to $\tfrac14$ and regret $0$ to $\tfrac12$ recomputed | §2, Instance D |
| 6 | Proposition S5: the descent is not in the day (a stripped call may be on the same day); no total definition | rewritten: rank by eligible publication-starts, total stage-by-stage stripping, silent traders, one fixed enumeration, induction on $t$ for causality and on the rank for stabilisation, the fixed point; the emitter is owed | §2, S5 |
| 7 | (S5) stages need not be finite, so count only start atoms with declared day at most $n$ | **does not apply as stated**: the library's stages are finite (`DeductiveProcess.D : ℕ → Finset Sentence`, `Framework/Criterion.lean:842`); the restricted count is kept | §2, S5 |
| 8 | S6's invariance was stated of the stage at the reading day, which is too weak | prefix invariance; the instance with a fact one day earlier | §2, (PI) |
| 9 | S6's local cell allowances must be kept until after summing over the one contributing cell | made explicit at every $n$, with the positive parts; re-derived, the earlier text already summed per occasion and left that order unwritten, so the finding is a repair of exposition, not of the bound | §2, S6 |
| 10 | S6's general clause needs a selector the same on both arms | TRUST's fixed report-only selectors; a record-reading selector only if evaluated on the stripped observation | §2, S6 |
| 11 | an approximate form with gain $\varepsilon_c$ and identification-and-balance error $\beta_c$ | added | §2, S6 |
| 12 | prefix invariance holds for an isolated forecasting task and can fail for advice that changes her later reports and acts; window zero does not give it; the input row claimed too much | stated; the row corrected | §2; §7 |
| 13 | the self-comparison account's four answers; it does not follow from her being a market | rewritten; declared a design principle | §1; §7 |
| 14 | sincerity and the class; "she learns nothing" in the selective instance | the supported class stated; the phrase made exact | §3 |
| 15 | admission on Theorem S6 is not his forecasting no harm | no charge declared zero; admission before evidence open | §4 |
| 16 | Proposition I3 is a conditional usefulness witness; Lemma L's trader on missing or contradictory literals | restated; the trader silent there | §5 |
| 17 | the nine standards for S6 | revised | §7 |
| 18 | uniqueness of the coupled run: the fixed data, and what it does not give | stated | `MEMBERSHIP.md` §1.2 (d′) |
