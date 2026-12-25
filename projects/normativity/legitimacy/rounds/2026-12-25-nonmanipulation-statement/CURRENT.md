# Non-manipulation, stated alone: where it stands (2026-12-25)

Paths are relative to this directory. Nothing here is registered; no Lean file belongs to the round.

**Verdict of the round.** NON-MANIPULATION-STATED-ALONE-ON-PAPER-A-DEFINITION-AND-TWO-THEOREMS-ASSEMBLED-FROM-THE-MERGED-NOTES-TWO-ADVISERS-AUTHORISATION-AND-THE-COUNTABLE-FAMILY-OPEN — a consolidation on paper that adds no Lean: the part of the legitimacy line that concerns manipulation, restricted to messages and stated in one place with proofs cited from the merged notes. The definition is a constraint at each step: a message is admitted when his forecast of her protected losses under it exceeds his forecast under a declared reference by at most a tolerance, coordinate by coordinate with positive parts and no netting, over a look-ahead window, the losses being threshold-bet losses on a grid and any declared execution loss for pressure. Theorem A: on stretches assigned by a fair coin to his message or to the reference, her realised worsening on each coordinate is in the long run at most his average forecast worsening, and with every choice admitted the weighted positive parts are at most the long-run tolerance; its sequence-level core is kernel-checked in earlier rounds, and balance, existence of the market for a generated run and membership of the test traders are as those rounds left them, in Lean for existence and on paper for the rest. Theorem B: for every decision that depends on one protected question and is taken from her report by a declared rule, her regret under his messages exceeds her regret under the reference by at most the tolerance scaled by the stakes; its finite-sample core is kernel-checked and the passage to limits is on paper. Proved on the page and read by nobody outside: that every message with one coordinate forecast worse beyond the tolerance is refused whatever the other coordinates gain; that Theorem A holds for any rule of choice that is a function of the record and of outside randomness and is recorded before the coin; that the two samples are immune to an instance in which a calendar pattern separates episodes selected at a vanishing rate from the rest; and the tail step for a countable family at sequence level. The constraint is stricter than the mistake account where a mistake is a forecast side effect and weaker where an attempt is forecast to fail, each with an exact instance. Against the reference under which he refrains the statement is non-manipulation; against the one under which he discloses it is a duty of candour, and one exact persuasion instance is uncharged under the first and charged under the second. Of five constructions that broke a shortened statement, the definition charges three, is immune to one, and does not block the fifth: two advisers who each comply at a positive tolerance and jointly keep her ignorant. Not given: a bound on the number of misleading steps at a finite time, a single decisive deception on an unlisted event, a reference that is itself innocent, her authorising an epistemic risk, usefulness. Living notes: STATEMENT.md, RELATED.md, REVIEWS.md. Open: items 210, 211, 212, 213.

## Standing of each part

| part | standing |
|---|---|
| `STATEMENT.md` §§1, 2: the setting; threshold-bet losses; pressure as an execution loss | restated from the merged notes; the representation of a decision's regret kernel-checked (`TrustPreservation.mixture`, `mixture_two`, `regret_proper`); pressure on paper (`../2026-12-07-guards/GUARDS.md` §4) |
| §2: the countable family | a target (item 211); the tail step proved on the page at sequence level, unread |
| §3: the definition; the four features with an exact instance each | the definition as merged (`DesignExploration.Explore.c`, `Admissible`); the instances exact, `run.py` |
| §4: the lemma and the two remarks | proved on the page, unread; instances exact |
| §5: Theorem A, (A2) from hypotheses on sequences | kernel-checked at sequence level in earlier rounds (`DesignExploration.Explore.conclusion4`, `CalledOffLearner.Learner.T1`) |
| §5: (A1); balance from the coin | on paper in the merged notes |
| §5 (i): any rule of choice; (ii): immunity of the samples | proved on the page, unread; (ii) checked at finite horizons by `run.py` |
| §5: existence; membership of the test traders | existence kernel-checked (`FirmOverTraders.exists_coupled_run`); membership on paper |
| §6: Theorem B | finite-sample core kernel-checked (`TrustPreservation.regret_inherit`); limits on paper; for a generated run as Theorem A |
| §7: the cap on a listed event | finite form kernel-checked (`ExposureGate.World.cap`); general form on paper; the trade-off a fact about the design with observations from `sim/` |
| §8: the two references; the instances | exact, `run.py`; the choice of reference open (item 213) |
| §9: the principal as an inductor | reception and the account layer kernel-checked at sequence level; the comparison with her own reference judgment on paper in a provisional form |
| §10: what is not covered | a list; two advisers open (item 212); authorisation an idea (item 213); a held-out case test not run (item 210) |
| §11: inputs and standards | a catalogue |
| `RELATED.md` | a reading note; ten citations verified against their listings |
| `sim/` | exploration code in floats; no result rests on it |

**Reopening conditions.** None: nothing is closed.
